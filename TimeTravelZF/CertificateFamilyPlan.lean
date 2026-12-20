import TimeTravelZF.CertificateFamilyFrame

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.FamilyCode
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible Inaccessible.Induction Inaccessible.Induction.Provenance
open Deduction.Permanent.Merge.Reserve.History.Generate.Command
open Deduction.Permanent.Merge.Reserve
open Transfer.Funded (Model)
variable {n m r : Nat} {Δ : List (Formula n)}
open Layout (scheme slotsFor)
variable {k : Nat} {u : Nat → Term 2} {w a b c : Term 2} {Γ : List (Formula 2)}

open Pattern (eval consEval)
open TreeScan.Travel.Reindex (compiledTable)
theorem joinEval (k : Nat) (u : Nat → Term 2) {ρ : Fin 2 → Nat} {x y z : Term 2}
    (e : eval ρ a = eval ρ x) (f : eval ρ b = eval ρ y) (g : eval ρ c = eval ρ z) :
    eval ρ (join k u a b c) = eval ρ (join k u x y z) := by
  simp only [join,Assembly.conj,consEval,e,f,g]

theorem exactFamily (k m : Nat) (M : Model) (scanner : Program 3) (test : Program 1)
    (p : Term n) (h : ∀ d, eval (two m M.sentence.code) (u d) = term (Pattern.up p d))
    (e : eval (two m M.sentence.code) a =
      eval (two m M.sentence.code) (Pattern.form (slotsFor k u) (intact test M.sentence (.var 10))))
    (f : eval (two m M.sentence.code) b =
      eval (two m M.sentence.code) (Pattern.form (slotsFor k u) (solvent test (.var 10))))
    (g : eval (two m M.sentence.code) c =
      eval (two m M.sentence.code) (Pattern.form (slotsFor k u) (journal k M scanner))) :
    eval (two m M.sentence.code) (join k u a b c) =
      formula (Full.family M scanner p test M.sentence k (History.header (M.input k p))
        (compiledTable (M.program k) p) (Launch.amount (.unary (M.fuel k) p))).property := by
  rw [joinEval k u e f g,joinEq,← splitScheme]
  exact Layout.propertyEval k m M scanner test p _ h

end TimeTravelZF.Arithmetic.Certificate.FamilyCode

namespace TimeTravelZF.Arithmetic.Certificate.Uniform
open Program PRLogic PRA Scan Assembly Inaccessible.Induction FamilyCode

def assembled (k : Nat) (u : Nat → Term 2) (a b c s t : Term 2) : HistoryPlan k :=
  ⟨Layout.amount k (u 0), FamilyCode.join k u a b c, s, t⟩

def assembledProof (k : Nat) (u : Nat → Term 2) (a b c s t : Term 2)
    (ok : ∀ d, Proof hypotheses (expression (Pattern.width width d) (u d)))
    (ha : Proof hypotheses (well (inner width) a)) (hb : Proof hypotheses (well (inner width) b))
    (hc : Proof hypotheses (well (inner width) c))
    (seed : (assembled k u a b c s t).First)
    (escape : (assembled k u a b c s t).Last) :
    Proof [] (unaryLaw (Checked.checker k) (atArity (Target.statement k))
      (assembled k u a b c s t).generator) :=
  (assembled k u a b c s t).canonical (Layout.amountOk k (ok 0)) (joinOk k ok ha hb hc) seed escape

end TimeTravelZF.Arithmetic.Certificate.Uniform