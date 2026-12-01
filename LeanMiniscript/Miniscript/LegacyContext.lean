import LeanMiniscript.Miniscript.OutputDescriptor
import LeanMiniscript.Properties.ResourceBounds

/-! Legacy and bare project extension outside BIP379. The context profile
follows rust-miniscript adf262b, src/miniscript/context.rs. -/

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Properties

inductive Target where
  | bare | p2sh
  deriving Repr, DecidableEq

/-- The P2SH redeem script must fit in one scriptSig stack element. -/
def Target.consensusScriptLimit : Target → Nat
  | .bare => MAX_SCRIPT_SIZE
  | .p2sh => MAX_SCRIPT_ELEMENT_SIZE

def Target.output : Target → ByteArray → ByteArray
  | .bare, script => script
  | .p2sh, script => ScriptBytes.p2sh script

/-- Top-level bare templates selected by rust-miniscript's standardness check. -/
def bareStandardTemplate : CoreFragment → Bool
  | .c (.pk_k _) | .c (.pk_h _) => true
  | .multi _ keys => keys.length ≤ 3
  | _ => false

mutual
  /-- Resolved SEC keys, literal widths and constructor restrictions of the
  extension. The profile excludes d: and or_i because BASE permits nonminimal
  selectors. These opcodes themselves are legal Script instructions. -/
  def fragmentAllowed : CoreFragment → Bool
    | .zero | .one => true
    | .pk_k k | .pk_h k => KeyEncoding.validatePublicKey k.bytes
    | .after n | .older n => 1 ≤ n && n < MAX_BIP_LOCK_VALUE
    | .sha256 h | .hash256 h => h.size == 32
    | .ripemd160 h | .hash160 h => h.size == 20
    | .d _ | .or_i _ _ | .multi_a _ _ => false
    | .a x | .s x | .c x | .v x | .j x | .n x => fragmentAllowed x
    | .and_v x y | .and_b x y | .or_b x y | .or_c x y | .or_d x y =>
      fragmentAllowed x && fragmentAllowed y
    | .andor x y z => fragmentAllowed x && fragmentAllowed y && fragmentAllowed z
    | .thresh k xs => 1 ≤ k && k ≤ xs.length && k < MAX_BIP_ARITHMETIC_VALUE && listAllowed xs
    | .multi k keys => 1 ≤ k && k ≤ keys.length && keys.length ≤ 20 &&
      keys.all (fun key => KeyEncoding.validatePublicKey key.bytes)

  def listAllowed : List CoreFragment → Bool
    | [] => true
    | x :: xs => fragmentAllowed x && listAllowed xs
end

/-- Evidence retained at the legacy compilation entry point. Common B/V/K/W
typing uses the pre-Tapscript modifier table. Key admissibility comes from
the legacy profile, which also admits uncompressed SEC keys. -/
structure Compiled (t : Target) (f : CoreFragment) where
  ty : MiniType
  typed : HasType .p2wsh f ty
  topLevel : ty.base = .B
  allowed : fragmentAllowed f = true
  bytes : ByteArray
  serialized : serializeScript (compileConcrete f) = .ok bytes
  sizeBound : bytes.size ≤ t.consensusScriptLimit
  satisfactionOps : Nat
  estimated : maxSatisfactionOpCount f = some satisfactionOps
  opsBound : satisfactionOps ≤ MAX_OPS_PER_SCRIPT

/-- Compile a legacy-profile fragment for BASE evaluation. Bare relay
templates are a separate policy check. -/
def compile? (t : Target) (f : CoreFragment) : Option (Compiled t f) := do
  let typed ← inferTyped .p2wsh f
  if top : typed.val.base = .B then
    if ok : fragmentAllowed f = true then
      match hs : serializeScript (compileConcrete f), ho : maxSatisfactionOpCount f with
      | .ok bytes, some ops =>
        if size : bytes.size ≤ t.consensusScriptLimit then
          if bound : ops ≤ MAX_OPS_PER_SCRIPT then
            some ⟨_, typed.property, top, ok, bytes, hs, size, ops, ho, bound⟩
          else none
        else none
      | _, _ => none
    else none
  else none

/-- The bare descriptor entry point applies the project's represented
standard bare templates to the checked BASE compiler. -/
def compileStandardBare? (f : CoreFragment) : Option (Compiled .bare f) :=
  if bareStandardTemplate f then compile? .bare f else none

end LeanMiniscript.Miniscript.Legacy
