import TimeTravelZF.CertificatePatternSlots
import TimeTravelZF.BoundaryTIProvenanceFrozenReflection

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Layout
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible Inaccessible.Induction Inaccessible.Induction.Provenance
open Deduction.Permanent.Merge.Reserve.History.Generate.Command
open Deduction.Permanent.Merge.Reserve
open Transfer.Funded (Model)
variable {n m r : Nat} {Δ : List (Formula n)}

/-! The archive row uses twenty projections, the proof input, six
header fields, the lookup table and the history. -/
def fields (k : Nat) (z t p c tab : Term n) :=
  Full.assignAll (History.header (Launch.root k c p)) tab t p (Answers.vector 20 z)

def pattern (k : Nat) : Fin 29 → Term 5 := fields k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

theorem headerSub (τ : Fin n → Term m) (g : Term n) :
    subHeader τ (History.header g) = History.header (g.subst τ) := by
  simp only [subHeader,History.header,History.dots0,History.graph0,History.marks0,
    History.fuel0,History.pin0,History.origin,Deduction.Permanent.chargedBody,
    Deduction.Target.body,Deduction.Target.pair,TreeScan.Travel.fst,TreeScan.Travel.snd,
    TreeScan.Travel.pair,Term.subst_binary,Term.subst_unary]

theorem fieldsSub (τ : Fin 5 → Term n) (k : Nat) (i : Fin 29) :
    (pattern k i).subst τ = fields k (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) i := by
  unfold pattern fields
  rw [Full.subAssign,headerSub,Restart.Cutoff.rootSub]
  rfl

def actual (k : Nat) (M : Model) (p tab : Term n) : Fin 5 → Term (n+2) :=
  Fin.cases (.var 0) (Fin.cases (.var 1) (Fin.cases (rise (rise p))
    (Fin.cases (.unary (M.fuel k) (rise (rise p))) (Fin.cases (rise (rise tab)) Fin.elim0))))

def scheme (k : Nat) (M : Model) (scanner : Program 3) (test : Program 1) :=
  Full.scheme M scanner test M.sentence k (Term.var (n := 29))

theorem property (k : Nat) (M : Model) (scanner : Program 3) (test : Program 1)
    (p tab b : Term n) :
    (Full.family M scanner p test M.sentence k (History.header (M.input k p)) tab b).property =
      Formula.ex ((scheme k M scanner test).subst
        (fun i => (pattern k i).subst (actual k M p tab))) := by
  unfold Full.family Full.atTape Full.storedAt scheme
  rw [Full.subScheme]
  simp only [Term.subst,fieldsSub,Frozen.Registers.headerUp]
  rfl

end TimeTravelZF.Arithmetic.Certificate.Layout