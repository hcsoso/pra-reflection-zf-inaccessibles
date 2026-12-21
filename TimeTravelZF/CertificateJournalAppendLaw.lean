import TimeTravelZF.CertificateJournalMembership

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.JournalExtension
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (freshOk up)
open Recover (fresh)
variable {n : Nat} {Δ : List (Formula n)} {w g m h p a e t : Term n}
set_option maxHeartbeats 1600000

open TreeScan.Travel (mem)
open ClaimCode.Path.ArithmeticRead (directValid)
variable {l : Term n} {L : HistoryInduction.Language}

def memberOk (hl : Proof Δ (expression w l)) :
    Proof Δ (well (.unary .succ w) (member (up l))) :=
  Pattern.formProof (directValid (twoOk (Instancing.shiftOk hl) (freshOk w))).valid
    (mem (.var 0) (.var 1))

def bookOk (hl : Proof Δ (expression w l)) (hp : Proof Δ (well (.unary .succ w) p))
    (ha : Proof Δ (well (.unary .succ w) a)) : Proof Δ (well w (book l p a)) :=
  allOk (arrowOk (memberOk hl) (arrowOk hp ha))

def appendLaw (ctx : Proof Δ (envOk w g)) (hl : Proof Δ (expression w l))
    (ht : Proof Δ (expression w t)) (hp : Proof Δ (well (.unary .succ w) p))
    (ha : Proof Δ (well (.unary .succ w) a)) :
    Row Δ w g (arrow (book l p a) (arrow (instanceOf a t) (book (appended l t) p a))) :=
  extendLaw ctx ht (memberOk hl) (memberOk (appendedOk hl ht)) hp ha (fun c => splitAt c hl ht)

def append (ctx : Proof Δ (envOk w g)) (hl : Proof Δ (expression w l))
    (ht : Proof Δ (expression w t)) (hp : Proof Δ (well (.unary .succ w) p))
    (ha : Proof Δ (well (.unary .succ w) a))
    (old : Row Δ w g (book l p a)) (saved : Row Δ w g (instanceOf a t)) :
    Row Δ w g (book (appended l t) p a) := by
  have ok := bookOk (appendedOk hl ht) hp ha
  have law := appendLaw ctx hl ht hp ha
  exact ⟨_,applyRow ctx ok
    (applyRow ctx (arrowOk (Instancing.preserves ha ht) ok) law.check old.check) saved.check⟩

def appendHistory (ctx : Proof Δ (envOk w g)) (hl : Proof Δ (expression w l))
    (ht : Proof Δ (expression w t)) (hp : Proof Δ (well (.unary .succ w) p))
    (ha : Proof Δ (well (.unary .succ w) a))
    (old : HistoryRow L Δ w g (book l p a)) (saved : HistoryRow L Δ w g (instanceOf a t)) :
    HistoryRow L Δ w g (book (appended l t) p a) :=
  (((appendLaw ctx hl ht hp ha).history L).apply old).apply saved

end TimeTravelZF.Arithmetic.Certificate.JournalExtension
