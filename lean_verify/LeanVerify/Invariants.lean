import LeanVerify.Transitions
namespace LeanVerify
def soulx_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= soulx_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
