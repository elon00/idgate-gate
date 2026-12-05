import LeanVerify.Security
namespace LeanVerify
theorem idgate_gate_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : idgate_gateMint st amt val = some st') :
    st'.totalSupply <= idgate_gateMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold idgate_gateMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem idgate_gate_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : idgate_gateMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold idgate_gateMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
