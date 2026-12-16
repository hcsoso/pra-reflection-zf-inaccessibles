import TimeTravelZF.LinkVaultGuardShift

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
open Source.Quote Library.Encode
variable {Γ H : Ctx} {A B : F}
def objects (old : Proof Δ (live w ctx a refs)) (same : Builds Δ (Library.Encode.env Γ) ctx)
    (x : Term n) : Proof Δ (live (Env.extended false w x)
      (val (Library.Encode.env (Γ.map F.lift))) a refs) := by
  have base := Rows.rewrite same.symmEq (.refl _) (.refl _) (Proof.conjRight old)
  refine .conjIntro (NumericRows.objectTail (.conjLeft old) same x)
    (shift F.lift (fun _ => rfl) (fun A => Signature.objects A Nat.succ) ?_ Γ base)
  intro A
  exact (Library.Partial.Walk.codeEq _ _).eqTrans ((Library.Partial.objectLift w x A).eqTrans
    (Library.Partial.Walk.codeEq _ _).symmEq)

def numbers (old : Proof Δ (live w ctx a refs)) (same : Builds Δ (Library.Encode.env Γ) ctx)
    (x : Term n) : Proof Δ (live (Env.extended true w x)
      (val (Library.Encode.env (Γ.map F.liftN))) a refs) := by
  have base := Rows.rewrite same.symmEq (.refl _) (.refl _) (Proof.conjRight old)
  refine .conjIntro (NumericRows.numberTail (.conjLeft old) same x)
    (shift F.liftN (fun _ => rfl) (fun A => Signature.numbers A nextVar) ?_ Γ base)
  intro A
  exact (Library.Partial.Walk.codeEq _ _).eqTrans ((Library.Partial.numberLift w x A).eqTrans
    (Library.Partial.Walk.codeEq _ _).symmEq)

def access (old : Proof Δ (live w ctx a refs)) (archive : Proof Δ (saved log))
    (links : Proof Δ (availableNow log ctx a refs)) (hit : Proof Δ (mem ctx (neg f))) :
    let t := pick ctx a (neg f)
    let r := pick ctx refs (neg f)
    let v := Exit.branch (counter t) (Annotation.frame t)
    Proof Δ (.conj (pointsTo log (size log) f t r)
      (.conj (live v (context r) (notes r) (children r)) (agreement w v f (sourceF r)))) := by
  have e := Links.choose links hit
  exact .conjIntro e (.conjIntro (recover archive e)
    ((select old hit).eqTrans (codeEq (branchNumbers _ _).symmEq (.refl _))))
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
