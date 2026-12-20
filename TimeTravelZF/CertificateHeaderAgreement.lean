import TimeTravelZF.CertificateDynamicStart

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 4000000

theorem frameHeader : headerWidth k ≤ frameWidth k :=
  (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))

def headerSlots (f : Program 1) : Fin 2 → Term 29 :=
  Fin.cases (.var 20) (Fin.cases (.unary f (.var 20)) Fin.elim0)

def rehead (k : Nat) (f : Program 1) (i : Fin 29) :=
  if 21 ≤ i.val ∧ i.val < 27 then (headPattern k i).subst (headerSlots f) else Term.var i

theorem headSub (σ : Fin 2 → Term n) (i : Fin 29) :
    (headPattern k i).subst σ = Layout.fields k .zero .zero (σ 0) (σ 1) .zero i := by
  unfold headPattern Layout.fields
  rw [Full.subAssign, Layout.headerSub, Restart.Cutoff.rootSub]
  simp only [Term.subst_zero,Term.subst]

theorem contextRehead (f : Program 1) :
    Full.contextAt (rehead k f) =
      History.header (Dynamic.startInput f k (.var (n := 29) 20)) := by
  unfold Full.contextAt
  simp only [rehead,headSub]
  rfl

def chooseInput : Fin 2 → Term 5 := Fin.cases (.var 2) (Fin.cases (.var 3) Fin.elim0)

theorem patternHead (i : Fin 29) (h : 21 ≤ i.val ∧ i.val < 27) :
    Layout.pattern k i = (headPattern k i).subst chooseInput := by
  rw [headSub]
  have cases₀ : i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 := by omega
  rcases cases₀ with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem exprSub (σ : Fin m → Term n) (τ : Fin j → Term m) (t : Term j) :
    Pattern.expr σ (t.subst τ) = Pattern.expr (fun i => Pattern.expr σ (τ i)) t := by
  induction t with
  | var => rfl
  | app f xs ih => simp only [Term.subst,Pattern.expr,ih]

def exprAgreement (σ τ : Fin m → Term 2) (eq : ∀ i, Proof hypotheses (.eq (σ i) (τ i)))
    (t : Term m) : Proof hypotheses (.eq (Pattern.expr σ t) (Pattern.expr τ t)) := by
  match t with
  | .var i => exact eq i
  | .app f xs =>
    exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (Slot.argsEq (xs := fun i => Pattern.expr σ (xs i)) (ys := fun i => Pattern.expr τ (xs i))
        (fun i => exprAgreement σ τ eq (xs i)))))

def headAgreement (d : Nat) (i : Fin 29) :
    let σ := Layout.slotsFor k z.input
    let S := z.frame k P
    let f := (z.bind k P).priceChannel k (frameWidth k)
    Proof hypotheses (.eq (σ d i) (S.expr (σ d) (rehead k f i))) := by
  dsimp only
  let σ := fun _ : Nat => Layout.slotsFor k z.input d
  let S := z.frame k P
  let f := (z.bind k P).priceChannel k (frameWidth k)
  let τ := Pattern.extend (Pattern.extend (Layout.arguments k z.input))
  let u := fun j => Pattern.expr (τ d) (chooseInput j)
  let v := S.plug σ (headerSlots f) 0
  by_cases h : 21 ≤ i.val ∧ i.val < 27
  · change Proof hypotheses (.eq (Pattern.expr (τ d) (Layout.pattern k i))
      (S.expr (σ 0) (rehead k f i)))
    rw [rehead,ite_eq_left h,patternHead k i h,exprSub,← S.plugTerm σ (headerSlots f) (headPattern k i)]
    have agree (j : Fin 2) : Proof hypotheses (.eq (u j) (v j)) := by
      refine Fin.cases ?_ (Fin.cases ?_ (fun l => Fin.elim0 l)) j
      · exact .refl _
      · exact z.priceAgreement k (frameWidth k) P (σ 0) (.var 20)
    have bound : Slot.termPeak (headPattern k i) < S.arity :=
      Nat.le_trans (Nat.succ_le_succ (Slot.below (fun j => Slot.termPeak (headPattern k j)) i))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (frameHeader k) (z.frameSize k P)))
    exact (exprAgreement u v agree _).eqTrans (S.staticTerm v _ bound)
  · rw [rehead,ite_eq_right h]
    exact .refl _

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
