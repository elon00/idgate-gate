import LeanVerify.Invariants
namespace LeanVerify
theorem idgate_gate_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : idgate_gateMint st amt val = none := by
  simp [idgate_gateMint, hLock]

theorem idgate_gate_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * idgate_gateUnitCostWei) : idgate_gateMint st amt val = none := by
  unfold idgate_gateMint
  simp [Nat.not_le_of_lt hUnder]

theorem idgate_gate_zero_owner_rejected (st : ContractState) :
    idgate_gateAcceptOwner st 0 = none := by
  simp [idgate_gateAcceptOwner]
end LeanVerify
