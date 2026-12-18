import TimeTravelZF.BoundaryTableRoofRun
import TimeTravelZF.BoundaryRowCommand
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Roofs

def kept (k : Nat) (N h u i E F p b j z c C D l f L r : Term n) :=
  Reserve.state k N h u i E F (Series.Dynamic.pagesAt k N p b r) (Series.Dynamic.boardAt k N p b r) j z c C D l f L

def base
    (ok : Proof Δ (Reserve.state k N h u i E F p b j z c C D l f L)) :
    Proof Δ (kept k N h u i E F p b j z c C D l f L .zero) := by
  exact Batch.move (Series.Dynamic.initialPages _ _ _ _) (Series.Dynamic.initialBoard _ _ _ _)
    (Reserve.pack (Reserve.birth _ _ _ _ (Reserve.unpack ok)))

def step
    (ok : Proof Δ (kept k N h u i E F p b j z c C D l f L r)) :
    Proof Δ (kept k N h u i E F p b j z c C D l f L (.unary .succ r)) := by
  exact Batch.move (Series.Dynamic.nextPages _ _ _ _ _) (Series.Dynamic.nextBoard _ _ _ _ _)
    (Reserve.pack (Reserve.birth _ _ _ _ (Reserve.unpack ok)))

def law (k : Nat) (N h u i E F p b j z c C D l f L r : Term n) :=
  Formula.imp (Reserve.state k N h u i E F p b j z c C D l f L)
    (kept k N h u i E F p b j z c C D l f L r)

theorem substLaw {m : Nat} (σ : Fin n → Term m) (k : Nat)
    (N h u i E F p b j z c C D l f L r : Term n) :
    (law k N h u i E F p b j z c C D l f L r).subst σ =
      law k (N.subst σ) (h.subst σ) (u.subst σ) (i.subst σ) (E.subst σ) (F.subst σ)
        (p.subst σ) (b.subst σ) (j.subst σ) (z.subst σ) (c.subst σ) (C.subst σ)
        (D.subst σ) (l.subst σ) (f.subst σ) (L.subst σ) (r.subst σ) := by
  have logs := fun (N h u j : Term n) (len : Nat) => (seriesSubst σ k N h u j len).1
  have boards := fun (N h u j : Term n) (len : Nat) => (seriesSubst σ k N h u j len).2
  simp only [law,kept,Reserve.state,Travel.slot,time,Series.handle,companions,mem,pair,
    Return.ordinary,dot,Return.same,inBoard,width,Internal.lower,fst,snd,tl,logs,boards,
    Series.Dynamic.pagesAt,Series.Dynamic.boardAt,Series.Dynamic.output,Permanent.run,runBatch,Target.pair,Series.Dynamic.batchCode,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one]

def advance (ih : Proof Δ (law k N h u i E F p b j z c C D l f L r)) :
    Proof Δ (law k N h u i E F p b j z c C D l f L (.unary .succ r)) := by
  exact .impIntro (step (.impElim (PRA.under _ ih) (.logical (.premise .zero))))

def uniform (k : Nat) (N h u i E F p b j z c C D l f L r : Term n) :
    Proof Δ (law k N h u i E F p b j z c C D l f L r) := by
  let A := law k (rise N) (rise h) (rise u) (rise i) (rise E) (rise F) (rise p) (rise b)
    (rise j) (rise z) (rise c) (rise C) (rise D) (rise l) (rise f) (rise L) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_ ?_
    · simp only [A,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (base (.logical (.premise .zero)))
    · simp only [A,atSuccessor,substLaw,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim r all

def preserve (r : Term n)
    (ok : Proof Δ (Reserve.state k N h u i E F p b j z c C D l f L)) :
    Proof Δ (kept k N h u i E F p b j z c C D l f L r) :=
  .impElim (uniform k N h u i E F p b j z c C D l f L r) ok

def identityLaw (k : Nat) (M p b i : Term n) :=
  Formula.imp (Identity.state k p b)
    (Identity.state k (Series.Dynamic.pagesAt k M p b i) (Series.Dynamic.boardAt k M p b i))

theorem substIdentity {m : Nat} (σ : Fin n → Term m) (k : Nat) (M p b i : Term n) :
    (identityLaw k M p b i).subst σ =
      identityLaw k (M.subst σ) (p.subst σ) (b.subst σ) (i.subst σ) := by
  simp only [identityLaw,Prefix.Check.stateSubst,Series.Dynamic.pagesAt,Series.Dynamic.boardAt,Series.Dynamic.output,Permanent.run,
    runBatch,Target.pair,Series.Dynamic.batchCode,pair,tl,fst,snd,Formula.subst,Term.subst_binary,
    Term.subst_unary]

def idFirst (k : Nat) (M p b : Term n) :
    Proof Δ (identityLaw k M p b .zero) :=
  .impIntro (Identity.rewriteState (Series.Dynamic.initialPages _ _ _ _)
    (Series.Dynamic.initialBoard _ _ _ _)
    (Identity.append _ _ _ _ _ (.logical (.premise .zero))))

def idStep (ih : Proof Δ (identityLaw k M p b i)) :
    Proof Δ (identityLaw k M p b (.unary .succ i)) :=
  .impIntro (Identity.rewriteState (Series.Dynamic.nextPages _ _ _ _ _)
    (Series.Dynamic.nextBoard _ _ _ _ _)
    (Identity.append _ _ _ _ _ (.impElim (PRA.under _ ih) (.logical (.premise .zero)))))

def identityAll (k : Nat) (M p b i : Term n) :
    Proof Δ (identityLaw k M p b i) := by
  let A := identityLaw k (rise M) (rise p) (rise b) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp
      (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _))
      (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,substIdentity,dropRise,Term.subst,Fin.cases_zero]
      exact idFirst _ _ _ _
    · simp only [A,atSuccessor,substIdentity,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (idStep (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substIdentity,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def write (k : Nat) (cfg : Header n) (src : Row n) (i : Term n) : Row n :=
  let b := debit src.board
  { src with
    log := Series.Dynamic.pagesAt k cfg.budget src.log b i
    board := Series.Dynamic.boardAt k cfg.budget src.log b i
    tape := addMove k src.tape .draw (Series.Dynamic.batchCode i) }

def execute (i : Term n) (old : Proof Δ (ready k cfg src))
    (ok : Proof Δ (nonzeroTerm (Frame.fuel src.board))) : Proof Δ (ready k cfg (write k cfg src i)) := by
  have board := Frame.paid ok
  have pre := setBoard old board
  have reserve := Reserve.pack (Reserve.changeControl (pair (charge src.board) (pointer src.board))
    (Reserve.unpack (Proof.conjRight pre)))
  exact .conjIntro (Series.Dynamic.replay i (.conjLeft pre)) (preserve i reserve)

def accept (ok : Proof Δ (nonzeroTerm (Frame.fuel src.board)))
    (out : Proof Δ (.eq R (encode (write k cfg src i))))
    (old : Proof Δ (safe k cfg src)) : Proof Δ (done k cfg src (decode R)) := by
  have eq := decodeEq out
  have readyNow := execute i (Proof.conjLeft old) ok
  have state := Proof.impElim (identityAll k cfg.budget src.log (debit src.board) i)
    (Prefix.Check.debitState (Proof.conjRight old))
  exact .conjIntro (.conjIntro (transfer eq readyNow) (Identity.matched eq state))
    (capture (act := .draw) (a := Series.Dynamic.batchCode i) (lastTape eq))

end Roofs
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
