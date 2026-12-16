import TimeTravelZF.LinkVaultCorrespondence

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
namespace Correspondence
open Library.Encode Source.Quote Library.Partial.Walk
variable {Γ H : Ctx} {A B : F}
def mapped (w v : Term n) (σ : F → F) (Γ : Ctx)
    (good : ∀ A, Proof Δ (.eq (Library.Partial.label w 0 A) (Library.Partial.label v 0 (σ A)))) :
    Proof Δ (matchesAt w v (val (Library.Encode.env Γ)) (val (Library.Encode.env (Γ.map σ)))) := by
  match Γ with
  | [] =>
    exact Rows.rewrite Library.Encode.zero.symmEq Library.Encode.zero.symmEq
      Library.Encode.zero.symmEq (Inputs.initial _ _)
  | A :: tail =>
    have left := cons (Library.Encode.ident (Δ := Δ) (form A))
      (Library.Encode.ident (Library.Encode.env tail))
    have right := cons (Library.Encode.ident (Δ := Δ) (form (σ A)))
      (Library.Encode.ident (Library.Encode.env (tail.map σ)))
    have e := (codeEq w A).eqTrans ((good A).eqTrans (codeEq v (σ A)).symmEq)
    exact Rows.rewrite left.symmEq right.symmEq right.symmEq (extend (mapped w v σ tail good) e)
termination_by structural Γ

def objects (w x : Term n) (same : Builds Δ (Library.Encode.env Γ) ctx) :
    Proof Δ (matchesAt w (Env.extended false w x) ctx (val (Library.Encode.env (Γ.map F.lift)))) :=
  Rows.rewrite same (.refl _) (.refl _)
    (mapped w _ F.lift Γ (fun A => (Library.Partial.objectLift w x A).symmEq))

def numbers (w x : Term n) (same : Builds Δ (Library.Encode.env Γ) ctx) :
    Proof Δ (matchesAt w (Env.extended true w x) ctx (val (Library.Encode.env (Γ.map F.liftN)))) :=
  Rows.rewrite same (.refl _) (.refl _)
    (mapped w _ F.liftN Γ (fun A => (Library.Partial.numberLift w x A).symmEq))

def onReturn (xs l j u : Term n) (q : Num)
    (hit : Proof Δ (pointsTo log (size log) (tagTerm 11 (val (form A))) t r))
    (body : Proof Δ (.eq (tl (sourceF r)) (val (form B))))
    (sender : Proof Δ (Library.Eval.sound w ctx)) (src : Builds Δ (Library.Encode.env Γ) ctx)
    (pos : A.instN q ∈ Γ)
    (link : Proof Δ (agreement w v (tagTerm 11 (val (form A))) (sourceF r)))
    (receiver : Proof Δ (Library.Eval.sound v h)) (dst : Builds Δ (Library.Encode.env H) h) :
    let y := reopened w (val (num q)) ctx xs l j h u r
    let fr := Env.extended true v (lhs y)
    let tail := val (Library.Encode.env (H.map F.liftN))
    Proof Δ (.conj (Library.Eval.sound fr (push (tl (sourceF r)) tail))
      (.conj (matchesAt v fr h tail)
        (agreement w fr (val (form (A.instN q))) (tl (sourceF r))))) := by
  let y := reopened w (val (num q)) ctx xs l j h u r
  have e := returnLink (ctx := ctx) xs l j h u q hit body link
  exact .conjIntro (returnSound xs l j u q hit body sender src pos link receiver dst)
    (.conjIntro (numbers v (lhs y) dst) (e.eqTrans (mapTwo (run true) body.symmEq (.refl _))))
end Correspondence
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
