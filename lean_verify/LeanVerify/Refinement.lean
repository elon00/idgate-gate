import LeanVerify.Correctness
namespace LeanVerify
def idgate_gateInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (idgate_gateMint idgate_gateInit 2 (2 * idgate_gateUnitCostWei)).isSome = true := by decide
example : idgate_gateMint { idgate_gateInit with locked := 2 } 1 idgate_gateUnitCostWei = none := by decide
example : idgate_gateAcceptOwner idgate_gateInit 0 = none := by decide
end LeanVerify
