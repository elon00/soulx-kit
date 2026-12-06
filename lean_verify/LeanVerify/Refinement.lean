import LeanVerify.Correctness
namespace LeanVerify
def soulx_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (soulx_kitMint soulx_kitInit 2 (2 * soulx_kitUnitCostWei)).isSome = true := by decide
example : soulx_kitMint { soulx_kitInit with locked := 2 } 1 soulx_kitUnitCostWei = none := by decide
example : soulx_kitAcceptOwner soulx_kitInit 0 = none := by decide
end LeanVerify
