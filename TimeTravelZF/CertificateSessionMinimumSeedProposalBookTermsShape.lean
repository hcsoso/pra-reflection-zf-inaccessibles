import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsState
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan
open TreeScan.Travel (fst snd pair plus)
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TupleCode (first rest)
open Uniform.Fields.SeedScanner.Sequence (headEq restEq)
open Script.Scan (nonzeroTerm liveEq needLive)
open Descend (arg deny)
open Traversal (choose)
open BodyInduction (twice minusTwo)
open ArityProgram (termArity)
variable {n m : Nat} {Δ : List (Formula n)}
variable {x y z a b c d e i f k s l t h j w u v g r B : Term n} {P : Program 2}
set_option maxRecDepth 7500
set_option maxHeartbeats 650000
set_option pp.maxSteps 140
attribute [local irreducible] Arithmetic.Certificate.program

def shape (h : Proof Δ (data s)) :
    Proof Δ (.eq (term s) (cons (kind s) (arg s))) := by
  have live := needLive h.conjLeft
  have nz : Proof Δ (nonzeroTerm (term s)) :=
    .impIntro (.impElim (PRA.under _ live)
      ((mapOne termArity (.logical (.premise .zero))).eqTrans (Bounds.nullEq Bounds.termRows)))
  have e := (PairRange.nonempty nz).symmEq
  exact e.eqTrans (mapTwo .nodeCode (headEq e).symmEq (restEq e).symmEq)

def shapeAt {j : Nat} (h : Proof Δ (data s)) (t : Proof Δ (tag s j)) :
    Proof Δ (.eq (term s) (cons (.numeral j) (arg s))) :=
  (shape h).eqTrans (mapTwo .nodeCode t (.refl _))

def bothAt {j : Nat} (h : Proof Δ (data s)) (t : Proof Δ (tag s j)) :
    Proof Δ (.eq (term s) (Translation.split (.numeral j) (Descend.lhs s) (Descend.rhs s))) :=
  (shapeAt h t).eqTrans (mapTwo .nodeCode (.refl _) (PairRange.allPairs _).symmEq)

def tailLt (h : Proof Δ (data s)) :
    Proof Δ (Internal.lower (term s) (.unary .succ (arg s))) :=
  replaceBound (shape h).symmEq (.refl _) (rightBound _ _)
def lhsLt {j : Nat} (h : Proof Δ (data s)) (t : Proof Δ (tag s j)) :
    Proof Δ (Internal.lower (term s) (.unary .succ (Descend.lhs s))) :=
  replaceBound (bothAt h t).symmEq (.refl _) (Translation.lhsLt _ _ _)
def rhsLt {j : Nat} (h : Proof Δ (data s)) (t : Proof Δ (tag s j)) :
    Proof Δ (Internal.lower (term s) (.unary .succ (Descend.rhs s))) :=
  replaceBound (bothAt h t).symmEq (.refl _) (Translation.rhsLt _ _ _)

def branch {A : Formula n} (ok : Proof Δ (data s))
    (f : ∀ j : Nat, j < 5 → Proof (tag s j :: Δ) (tag s j) → Proof (tag s j :: Δ) A) :
    Proof Δ A := by
  let p₀ := kind s
  let p₁ := Term.unary .pred p₀
  let Γ₁ := Formula.eq p₀ (.unary .succ p₁) :: Δ
  refine casesOf (zeroCases p₀) ?_ ?_
  · exact .impElim (PRA.under _ (Proof.impIntro (f 0 (by decide) (.logical (.premise .zero)))))
      assumeEq
  have h₁ : Proof Γ₁ (.eq (kind s) (.unary .succ p₁)) :=
    assumeEq
  let p₂ := Term.unary .pred p₁
  let Γ₂ := Formula.eq p₁ (.unary .succ p₂) :: Γ₁
  refine casesOf (zeroCases p₁) ?_ ?_
  · exact .impElim (PRA.under _ (PRA.under (.eq p₀ (.unary .succ p₁)) (Proof.impIntro (f 1 (by decide) (.logical (.premise .zero))))))
      ((PRA.under _ h₁).eqTrans (mapOne .succ assumeEq))
  have h₂ : Proof Γ₂ (.eq (kind s) (.unary .succ (.unary .succ p₂))) :=
    (PRA.under _ h₁).eqTrans (mapOne .succ assumeEq)
  let p₃ := Term.unary .pred p₂
  let Γ₃ := Formula.eq p₂ (.unary .succ p₃) :: Γ₂
  refine casesOf (zeroCases p₂) ?_ ?_
  · exact .impElim (PRA.under _ (PRA.under (.eq p₁ (.unary .succ p₂)) (PRA.under (.eq p₀ (.unary .succ p₁)) (Proof.impIntro (f 2 (by decide) (.logical (.premise .zero)))))))
      ((PRA.under _ h₂).eqTrans (mapOne .succ (mapOne .succ assumeEq)))
  have h₃ : Proof Γ₃ (.eq (kind s) (.unary .succ (.unary .succ (.unary .succ p₃)))) :=
    (PRA.under _ h₂).eqTrans (mapOne .succ (mapOne .succ assumeEq))
  let p₄ := Term.unary .pred p₃
  let Γ₄ := Formula.eq p₃ (.unary .succ p₄) :: Γ₃
  refine casesOf (zeroCases p₃) ?_ ?_
  · exact .impElim (PRA.under _ (PRA.under (.eq p₂ (.unary .succ p₃)) (PRA.under (.eq p₁ (.unary .succ p₂)) (PRA.under (.eq p₀ (.unary .succ p₁)) (Proof.impIntro (f 3 (by decide) (.logical (.premise .zero))))))))
      ((PRA.under _ h₃).eqTrans (mapOne .succ (mapOne .succ (mapOne .succ assumeEq))))
  have h₄ : Proof Γ₄ (.eq (kind s) (.unary .succ (.unary .succ (.unary .succ (.unary .succ p₄))))) :=
    (PRA.under _ h₃).eqTrans (mapOne .succ (mapOne .succ (mapOne .succ assumeEq)))
  let p₅ := Term.unary .pred p₄
  let Γ₅ := Formula.eq p₄ (.unary .succ p₅) :: Γ₄
  refine casesOf (zeroCases p₄) ?_ ?_
  · exact .impElim (PRA.under _ (PRA.under (.eq p₃ (.unary .succ p₄)) (PRA.under (.eq p₂ (.unary .succ p₃)) (PRA.under (.eq p₁ (.unary .succ p₂)) (PRA.under (.eq p₀ (.unary .succ p₁)) (Proof.impIntro (f 4 (by decide) (.logical (.premise .zero)))))))))
      ((PRA.under _ h₄).eqTrans (mapOne .succ (mapOne .succ (mapOne .succ (mapOne .succ assumeEq)))))
  have h₅ : Proof Γ₅ (.eq (kind s) (.unary .succ (.unary .succ (.unary .succ (.unary .succ (.unary .succ p₅)))))) :=
    (PRA.under _ h₄).eqTrans (mapOne .succ (mapOne .succ (mapOne .succ (mapOne .succ assumeEq))))
  have a : Proof Γ₅ (data s) := PRA.under _ (PRA.under _ (PRA.under _ (PRA.under _ (PRA.under _ ok))))
  have q := (shape a).eqTrans (mapTwo .nodeCode h₅ (.refl _))
  exact .absurd ((needLive a.conjLeft).impElim
    ((mapOne termArity q).eqTrans (Bounds.overflow Bounds.termRows _ _)))

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
