import TimeTravelZF.CertificateJournalUniversal

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.JournalExtension
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (freshOk up)
open Recover (fresh)
variable {n : Nat} {Δ : List (Formula n)} {w g m h p a e t : Term n}
set_option maxHeartbeats 1600000

open TreeScan.Travel (mem snoc)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Register (lastProof)
variable {l : Term n}

def two (x y : Term n) : Fin 2 → Term n := Fin.cases x (Fin.cases y Fin.elim0)
def appended (l t : Term n) := Pattern.expr (two l t) (snoc (.var 0) (.var 1))
def member (l : Term n) := Pattern.form (direct (two l fresh)) (mem (.var 0) (.var 1))
def book (l p a : Term n) := allLines (member (up l)) p a

def twoOk {x y : Term n} (hx : Proof Δ (expression w x)) (hy : Proof Δ (expression w y)) :
    ∀ i, Proof Δ (expression w (two x y i)) :=
  fun i => Fin.cases hx (Fin.cases hy (fun j => Fin.elim0 j)) i

def appendedOk (hl : Proof Δ (expression w l)) (ht : Proof Δ (expression w t)) :
    Proof Δ (expression w (appended l t)) :=
  Pattern.exprProof _ (twoOk hl ht) (snoc (.var 0) (.var 1))

def shiftedLog (l t : Term n) :
    Proof Δ (.eq (up (appended l t)) (appended (up l) (up t))) := by
  have e : ∀ i, Proof Δ (.eq (Walk.Action.term .shift .zero (two l t i))
      (two (up l) (up t) i)) :=
    fun i => Fin.cases (Walk.Action.shiftTerm _ _).symmEq
      (Fin.cases (Walk.Action.shiftTerm _ _).symmEq (fun j => Fin.elim0 j)) i
  exact (Walk.Action.shiftTerm _ _).eqTrans
    (Template.Standard.copyExpr .shift .zero _ _ e (snoc (.var 0) (.var 1)))

def memberMove {x y : Term n} (h : Proof Δ (.eq x y)) :
    Proof Δ (.eq (member x) (member y)) :=
  pairMove 1 (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode h (.refl _))))) (.refl _)

def splitAt (ctx : Proof Δ (envOk (.unary .succ w) g))
    (hl : Proof Δ (expression w l)) (ht : Proof Δ (expression w t)) :
    Row Δ (.unary .succ w) g
      (fork (member (up (appended l t))) (member (up l)) (equals (up t) fresh)) := by
  let xs : Fin 3 → Term n := Fin.cases (up l) (Fin.cases (up t) (Fin.cases fresh Fin.elim0))
  have ok : ∀ i, Proof Δ (expression (.unary .succ w) (xs i)) :=
    fun i => Fin.cases (Instancing.shiftOk hl)
      (Fin.cases (Instancing.shiftOk ht) (Fin.cases (freshOk w) (fun j => Fin.elim0 j))) i
  let r := Template.Standard.applyFixed (directValid ok) (fromEnv ctx)
    (lastProof (.var 0) (.var 1) (.var 2))
  exact r.cast (pairMove 3 (memberMove (shiftedLog l t)).symmEq (.refl _))

end TimeTravelZF.Arithmetic.Certificate.JournalExtension
