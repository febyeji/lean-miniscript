#include <primitives/transaction.h>
#include <script/interpreter.h>
#include <script/script_error.h>
#include <util/strencodings.h>

#include <iostream>
#include <sstream>
#include <stdexcept>

// Generated from script_error.h in the pinned source tree.
#include "script_error_names.inc"

static std::vector<unsigned char> Bytes(const std::string& word)
{
    if (word == "-") return {};
    auto bytes = TryParseHex<unsigned char>(word);
    if (!bytes) throw std::invalid_argument("invalid hex");
    return *bytes;
}

static CScript Script(const std::string& word)
{
    const auto bytes = Bytes(word);
    return {bytes.begin(), bytes.end()};
}

static ScriptError Verify(std::istringstream& in)
{
    uint64_t mask;
    CAmount amount;
    std::string sig_hex, pub_hex;
    if (!(in >> mask >> amount >> sig_hex >> pub_hex) || !MoneyRange(amount) || mask > MAX_SCRIPT_VERIFY_FLAGS) {
        throw std::invalid_argument("invalid fixture header");
    }
    const auto flags = script_verify_flags::from_int(mask);
    using enum script_verify_flag_name;
    if (((flags & SCRIPT_VERIFY_CLEANSTACK) && !(flags & SCRIPT_VERIFY_WITNESS)) ||
        ((flags & SCRIPT_VERIFY_WITNESS) && !(flags & SCRIPT_VERIFY_P2SH))) {
        throw std::invalid_argument("inadmissible VerifyScript flags");
    }
    const auto sig = Script(sig_hex);
    const auto pub = Script(pub_hex);
    CScriptWitness witness;
    for (std::string word; in >> word;) witness.stack.push_back(Bytes(word));

    // Match Core's script_tests credit/spend pair and Lean's coreFixtureTransaction.
    CMutableTransaction credit;
    credit.version = 1;
    credit.vin.resize(1);
    credit.vin[0].scriptSig = CScript{} << OP_0 << OP_0;
    credit.vout.emplace_back(amount, pub);
    CMutableTransaction spend;
    spend.version = 1;
    spend.vin.emplace_back(CTransaction{credit}.GetHash(), 0, sig);
    spend.vin[0].scriptWitness = witness;
    spend.vout.emplace_back(amount, CScript{});
    const CTransaction tx{spend};
    PrecomputedTransactionData data;
    data.Init(tx, {credit.vout[0]}, true);
    const TransactionSignatureChecker checker{&tx, 0, amount, data, MissingDataBehavior::ASSERT_FAIL};
    ScriptError error = SCRIPT_ERR_UNKNOWN_ERROR;
    const bool valid = VerifyScript(sig, pub, &witness, flags, checker, &error);
    if (valid != (error == SCRIPT_ERR_OK)) throw std::logic_error("inconsistent Core verdict");
    return error;
}

int main()
{
    try {
        for (std::string line; std::getline(std::cin, line);) {
            std::istringstream in{line};
            std::cout << ErrorName(Verify(in)) << '\n';
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
    return std::cin.bad() ? 2 : 0;
}
