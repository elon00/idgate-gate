import LeanVerify.Transitions
namespace LeanVerify
def idgate_gateSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= idgate_gateMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
