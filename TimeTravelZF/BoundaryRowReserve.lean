import TimeTravelZF.BoundaryRowChecked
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

def move (log : Proof Δ (.eq P p)) (board : Proof Δ (.eq B b))
    (ok : Proof Δ (Reserve.state k N h u i E F p b j z c C D l f L)) :
    Proof Δ (Reserve.state k N h u i E F P B j z c C D l f L) := by
  have data := Reserve.unpack ok
  have w := mapOne (Machine.width k) board.symmEq
  have marks := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode board))
  have graph := mapOne .leftCode (mapOne .leftCode (mapOne .rightCode board))
  exact Reserve.pack {
    past := (mapTwo Lists.lookup log (.refl _)).eqTrans data.past
    mark := changeMem marks data.mark
    key := (mapTwo (Machine.ordinary k) board (.refl _)).eqTrans data.key
    marker := (mapTwo (Machine.ordinary k) board (.refl _)).eqTrans data.marker
    seen := data.seen
    domain := data.domain
    graph := data.graph
    hj := replaceBound w (.refl _) data.hj
    hl := replaceBound w (.refl _) data.hl
    hf := replaceBound w (.refl _) data.hf
    selfLink := changeMem graph data.selfLink
    credit := data.credit }

def kept (k : Nat) (N h u i E F p b j z c C D l f L x r : Term n) :=
  Reserve.state k N h u i E F (pagesAt k N p b x r) (boardAt k N p b x r) j z c C D l f L

def base (hx : Proof Δ (inBoard k b x))
    (ok : Proof Δ (Reserve.state k N h u i E F p b j z c C D l f L)) :
    Proof Δ (kept k N h u i E F p b j z c C D l f L x .zero) := by
  have eq := readBack (firstOutput N p hx)
  exact move (leftField eq) (rightField eq)
    (Reserve.pack (Reserve.birth _ _ _ _ (Reserve.unpack ok)))

def step (hx : Proof Δ (inBoard k b x))
    (ok : Proof Δ (kept k N h u i E F p b j z c C D l f L x r)) :
    Proof Δ (kept k N h u i E F p b j z c C D l f L x (.unary .succ r)) := by
  have eq := readBack (nextOutput (success N p r hx))
  exact move (leftField eq) (rightField eq)
    (Reserve.pack (Reserve.birth _ _ _ _ (Reserve.unpack ok)))

def law (k : Nat) (N h u i E F p b j z c C D l f L x r : Term n) :=
  Formula.imp (inBoard k b x) (.imp (Reserve.state k N h u i E F p b j z c C D l f L)
    (kept k N h u i E F p b j z c C D l f L x r))

theorem free (k : Nat) (N h u i E F p b j z c C D l f L : Term n) :
    QuantifierFree (Reserve.state k N h u i E F p b j z c C D l f L) :=
  (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))))))))))

theorem substLaw {m : Nat} (σ : Fin n → Term m) (k : Nat)
    (N h u i E F p b j z c C D l f L x r : Term n) :
    (law k N h u i E F p b j z c C D l f L x r).subst σ =
      law k (N.subst σ) (h.subst σ) (u.subst σ) (i.subst σ) (E.subst σ) (F.subst σ)
        (p.subst σ) (b.subst σ) (j.subst σ) (z.subst σ) (c.subst σ) (C.subst σ)
        (D.subst σ) (l.subst σ) (f.subst σ) (L.subst σ) (x.subst σ) (r.subst σ) := by
  have logs := fun (N h u j : Term n) (len : Nat) => (seriesSubst σ k N h u j len).1
  have boards := fun (N h u j : Term n) (len : Nat) => (seriesSubst σ k N h u j len).2
  simp only [law,kept,Reserve.state,Travel.slot,time,Series.handle,companions,mem,pair,
    Return.ordinary,dot,Return.same,inBoard,width,Internal.lower,fst,snd,tl,logs,boards,
    pagesAt,boardAt,output,Permanent.run,runBatch,Target.pair,batchCode,Formula.subst,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_one]

def advance (ih : Proof Δ (law k N h u i E F p b j z c C D l f L x r)) :
    Proof Δ (law k N h u i E F p b j z c C D l f L x (.unary .succ r)) := by
  let A := inBoard k b x
  let B := Reserve.state k N h u i E F p b j z c C D l f L
  have hx : Proof (B :: A :: Δ) A := .logical (.premise (.succ .zero))
  have old := Proof.impElim (.impElim (PRA.under B (PRA.under A ih)) hx)
    (.logical (.premise .zero))
  exact .impIntro (.impIntro (step hx old))

def uniform (k : Nat) (N h u i E F p b j z c C D l f L x r : Term n) :
    Proof Δ (law k N h u i E F p b j z c C D l f L x r) := by
  let A := law k (rise N) (rise h) (rise u) (rise i) (rise E) (rise F) (rise p) (rise b)
    (rise j) (rise z) (rise c) (rise C) (rise D) (rise l) (rise f) (rise L) (rise x) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (base (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
    · simp only [A,atSuccessor,substLaw,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim r all

def preserve (r : Term n) (hx : Proof Δ (inBoard k b x))
    (ok : Proof Δ (Reserve.state k N h u i E F p b j z c C D l f L)) :
    Proof Δ (kept k N h u i E F p b j z c C D l f L x r) :=
  .impElim (.impElim (uniform k N h u i E F p b j z c C D l f L x r) hx) ok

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
