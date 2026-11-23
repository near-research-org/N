import FTNDirectPDE
namespace FTNDirectPDECertificate
 theorem PDE_implies_RH : (∃ G : FTNTwoInputPreview.Field, FTNDirectPDE.Problem G) → RiemannHypothesis :=
  FTNDirectPDE.RH_iff_direct_PDE.mpr
 theorem RH_implies_PDE : RiemannHypothesis → ∃ G : FTNTwoInputPreview.Field, FTNDirectPDE.Problem G :=
  FTNDirectPDE.RH_iff_direct_PDE.mp
end FTNDirectPDECertificate
#check @FTNDirectPDE.RH_iff_direct_PDE
#print axioms FTNDirectPDECertificate.PDE_implies_RH
#print axioms FTNDirectPDECertificate.RH_implies_PDE
