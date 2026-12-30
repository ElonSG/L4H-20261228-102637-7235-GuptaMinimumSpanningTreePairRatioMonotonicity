import GuptaPackedChecks
import GuptaPackedKernelNumerical

namespace GuptaComponentIntegral

theorem frozen_ranges_packed_sixty :
    (∀ n : ℕ, 3 ≤ n → n < 60 → ratioIncreases n 0 2) ∧
      (∀ n : ℕ, 4 ≤ n → n < 60 → ratioIncreases n 2 3) :=
  packedChecks_sound (by omega) packed_kernel_sixty.1

#print axioms frozen_ranges_packed_sixty

end GuptaComponentIntegral
