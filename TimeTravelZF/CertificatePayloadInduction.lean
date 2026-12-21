import TimeTravelZF.CertificatePayloadFurther
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Procedure
open Program PRLogic PRA PRA.Specialize
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan TreeScan.Travel Answers
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
set_option maxHeartbeats 1800000


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Template Assembly
open Template.Standard (Admissible)

def extensionLaw (gt : 3 < slot.arity) (k : Nat) (D : Formula 29)
    (old p c tab : Term n) (s : State n) (labels tape shelf : Term n) :
    Procedure slot [] (.imp (.eq (.binary (language k).proper old s.current.tape) .one)
      (.imp (.eq (.binary (language k).legal (budget k p c) s.current.tape) .one)
        (.imp (D.subst (destinations (History.header (Launch.root k c p)) tab p s labels tape shelf))
          ((further k D).subst (nextSlots old p c tab))))) :=
  .impIntro (.impIntro (.impIntro
    (introduceFurther gt k D old p c tab s labels tape shelf
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

variable {Ξ : List (Formula 2)} {w : Term 2} {σ : Pattern.Slots 2 n}

/-- Use the object-level deduction even when properness came from induction
on histories. Only the three premises are supplied by the caller. -/
def extensionRow (gt : 3 < slot.arity) (ok : slot.Good Ξ)
    (v : Admissible Ξ σ w) (G : Ambient Ξ w) (k : Nat) (D : Formula 29)
    (old p c tab : Term n) (s : State n) (labels tape shelf : Term n)
    (edge : HistoryRow (language k) Ξ w (G.tail 0)
      (slot.form σ (.eq (.binary (language k).proper old s.current.tape) .one)))
    (legal : HistoryRow (language k) Ξ w (G.tail 0)
      (slot.form σ (.eq (.binary (language k).legal (budget k p c) s.current.tape) .one)))
    (data : HistoryRow (language k) Ξ w (G.tail 0)
      (slot.form σ (D.subst (destinations (History.header (Launch.root k c p))
        tab p s labels tape shelf)))) :
    HistoryRow (language k) Ξ w (G.tail 0)
      (slot.form σ ((further k D).subst (nextSlots old p c tab))) := by
  let law := extensionLaw gt k D old p c tab s labels tape shelf
  let h := (law.run ok v G).history (language k)
  exact HistoryRow.apply (HistoryRow.apply (HistoryRow.apply h edge) legal) data

end TimeTravelZF.Arithmetic.Certificate.Parameter.Procedure