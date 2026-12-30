import GuptaPackedFiniteDraft

namespace GuptaComponentIntegral

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem packed_kernel_sixty :
    let bounds := packedBounds 60
    packedChecks 60 bounds = true ∧
      bounds[60]! = (1368487294489295,1368487294489296) := by
  decide +kernel

#print axioms packed_kernel_sixty

end GuptaComponentIntegral
