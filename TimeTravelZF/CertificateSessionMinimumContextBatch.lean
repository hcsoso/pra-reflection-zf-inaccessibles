import TimeTravelZF.CertificateSessionMinimumContextCode
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.ContextCode
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel (fst snd pair)
open PathFold.Packed
open Uniform (hypotheses admissible)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Pattern (Slots)
variable {m : Nat} {w g t a : Term 2} {σ : Slots 2 m} {S : Slot 2}
set_option maxHeartbeats 450000
set_option maxRecDepth 4000

open HistoryInduction
variable {L : Language}

def aligned (v : Admissible hypotheses σ w) (d : Nat) (i : Fin m) :
    Proof hypotheses (.eq (direct (σ 0) d i) (σ d i)) := by
  induction d with
  | zero => exact .refl _
  | succ d ih =>
    have u := (directValid (v.valid 0)).stable.shift d 0 (Nat.zero_le _) i
    have z := v.stable.shift d 0 (Nat.zero_le _) i
    exact u.symmEq.eqTrans ((Walk.Action.shiftTerm _ _).symmEq.eqTrans
      ((mapTwo Shift.expr ih (.refl _)).eqTrans ((Walk.Action.shiftTerm _ _).eqTrans z)))

def compile {A : Formula m} (ok : S.Good hypotheses) (v : Admissible hypotheses σ w)
    (rule : Procedure (Rename.slot shrink S) [] A) (L : Language) :
    HistoryRow L (assumptions w) (w.subst shrink) (.var 1)
      ((S.form (direct (σ 0)) A).subst shrink) := by
  rw [Rename.slotForm]
  have ctx : Proof (assumptions w) (envOk (w.subst shrink) (.var 1)) := .logical (.premise .zero)
  exact (rule.run (symbols w ok) (valid v) (ClaimCode.Path.fromEnv ctx)).history L

def specialize (h : Proof hypotheses (envOk w g))
    (r : HistoryRow L (assumptions w) (w.subst shrink) (.var 1) (a.subst shrink)) :
    Proof hypotheses ((rules L).ok (r.code.subst (expand g)) w g a) := by
  have p := restore (a := a) (t := Scan.read (rules L).scanner r.code) h r.check
  rw [Scan.read,Term.subst_unary] at p
  exact p

theorem substituted {f : Term 2 → Term 2} (h : Expressible f) (r : Term 2) :
    Expressible (fun xs => r.subst (expand (f xs))) := by
  obtain ⟨u,e⟩ := h
  let τ : Fin 2 → Term 3 := slots (lift (pair (.var 0) (.var 1))) u
  refine ⟨r.subst τ,fun xs => ?_⟩
  rw [Specialize.termComp]
  have q : (fun i => (τ i).subst (bind xs)) = expand (f xs) := by
    funext i
    exact Fin.cases (liftEq _ _) (Fin.cases (e xs) (fun j => Fin.elim0 j)) i
  rw [q]

/-- One primitive recursive proof program for a family of contexts. -/
structure Batch (L : Language) (w : Term 2) (G A : Term 2 → Term 2) where
  code : Term 2 → Term 2
  expr : Expressible code
  check : ∀ xs, Proof hypotheses ((rules L).ok (code xs) w (G xs) (A xs))

variable {G A B : Term 2 → Term 2}
def Batch.row (b : Batch L w G A) (xs : Term 2) :
    HistoryRow L hypotheses w (G xs) (A xs) := ⟨_,b.check xs⟩

def fixed {D : Formula m} (ok : S.Good hypotheses) (v : Admissible hypotheses σ w)
    (rule : Procedure (Rename.slot shrink S) [] D)
    (hg : Expressible G) (ctx : ∀ xs, Proof hypotheses (envOk w (G xs))) :
    Batch L w G (fun _ => S.form σ D) := by
  let r := compile ok v rule L
  refine ⟨_,substituted hg r.code,fun xs => ?_⟩
  let h : HistoryRow L hypotheses w (G xs) (S.form (direct (σ 0)) D) :=
    ⟨_,specialize (ctx xs) r⟩
  exact (h.cast (Uniform.Fields.sameForm S _ _ (aligned v) D)).check

def Batch.apply (r : Batch L w G (fun xs => arrow (A xs) (B xs)))
    (s : Batch L w G A) (h : Expressible A) : Batch L w G B where
  code xs := MP.code (A xs) (r.code xs) (s.code xs)
  expr := Expressible.cons (Expressible.const _) (h.cons (r.expr.cons s.expr))
  check xs := ((r.row xs).apply (s.row xs)).check

def Batch.cast (r : Batch L w G A)
    (e : ∀ xs, Proof hypotheses (.eq (A xs) (B xs))) : Batch L w G B :=
  ⟨r.code,r.expr,fun xs => ((r.row xs).cast (e xs)).check⟩

def Batch.context {H : Term 2 → Term 2} (r : Batch L w G A)
    (e : ∀ xs, Proof hypotheses (.eq (G xs) (H xs))) : Batch L w H A :=
  ⟨r.code,r.expr,fun xs => ((r.row xs).context (e xs)).check⟩

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.ContextCode
