import LeanVerify.Invariants
namespace LeanVerify
theorem soulx_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : soulx_kitMint st amt val = none := by
  simp [soulx_kitMint, hLock]

theorem soulx_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * soulx_kitUnitCostWei) : soulx_kitMint st amt val = none := by
  unfold soulx_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem soulx_kit_zero_owner_rejected (st : ContractState) :
    soulx_kitAcceptOwner st 0 = none := by
  simp [soulx_kitAcceptOwner]
end LeanVerify
