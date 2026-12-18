import TimeTravelZF.BoundaryHistoryInduction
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

def seedRow (k : Nat) (g t : Term n) : Row n :=
  let cfg := header g
  let N := cfg.budget
  let h := cfg.archive
  let u := cfg.base
  let i := cfg.height
  let j := Series.handle k N h u i 2
  let z := Series.handle k N h u i 3
  ⟨Series.logAt k N h u i 4, Series.body k N h u i 4, j, z, N, indices j, indices z,
    cfg.domain, cfg.graph, N, Series.tapeAt k t i 4⟩

/-- Starting tape, original parameters and row encoding. No replay
state equation for any later tape occurs in this premise. -/
def starts (k : Nat) (g t : Term n) :=
  let cfg := header g
  Formula.conj (.eq (resultAt k cfg.budget t)
    (.unary .succ (Target.board cfg.archive (dots0 g) (graph0 g) (marks0 g)
      (.unary .succ (.unary .succ (fuel0 g))) (pin0 g))))
    (.conj (Internal.lower (.numeral k) cfg.height)
      (.conj (inBoard k cfg.base cfg.domain)
        (.conj (inBoard k cfg.base cfg.graph)
          (matchesRow (row g .zero) (seedRow k g t)))))

def beginRow (h : Proof Δ (starts k g t)) : Proof Δ (valid k g .zero) := by
  have h1 := Proof.conjRight h
  have h2 := Proof.conjRight h1
  have h3 := Proof.conjRight h2
  have step := Series.runEq (.conjLeft h) (.conjLeft h1) 3
  exact transfer (.conjRight h3) (.conjIntro step
    (pack (initial _ _ _ (.conjLeft h2) (.conjLeft h3))))

def prefixRow (h : Proof Δ (starts k g t)) (ok : Proof Δ (Inputs.passes (test k) J g))
    (le : Proof Δ (Internal.lower J i)) :
    Proof Δ (valid k g i) := by
  have shorter := Proof.impElim (Inputs.monotone (test k) i g (.binary .sub J i))
    ((mapTwo (Inputs.check (test k)) le (.refl _)).eqTrans ok)
  exact .impElim (.impElim (allRows k g i) (beginRow h)) shorter

def accepted (k : Nat) (g i : Term n) :=
  Formula.conj (.eq (.binary (game k).legal (header g).budget (row g i).tape) .one)
    (valid k g i)

def replay (h : Proof Δ (starts k g t)) (ok : Proof Δ (Inputs.passes (test k) J g))
    (le : Proof Δ (Internal.lower J i)) :
    Proof Δ (accepted k g i) := by
  have seen := prefixRow h ok le
  exact .conjIntro (legal (.conjLeft seen)) seen

def replayLaw (k : Nat) (g t J i : Term n) :=
  Formula.imp (starts k g t)
    (.imp (Inputs.passes (test k) J g)
    (.imp (Internal.lower J i)
    (accepted k g i)))

set_option maxRecDepth 5000 in
def replayInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all
      (replayLaw k (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact replay
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def challengeAt (k : Nat) (g i x y : Term n) :=
  let cfg := header g
  let cur := row g i
  Formula.conj (nonzeroTerm cfg.budget)
    (.conj (Internal.lower cur.grade .one)
      (.conj (Internal.lower cfg.height (level k cfg.base cfg.domain))
        (.conj (inBoard k cur.board x)
          (.conj (inBoard k cur.board y)
            (.conj (mem (down cur.board) (pair x cur.domain))
              (Internal.lower cfg.height (level k cur.board y)))))))

def response (k : Nat) (g i x y : Term n) :=
  let cfg := header g
  let cur := row g i
  answer k cfg.budget cfg.archive (dots0 g) (graph0 g) (marks0 g) (fuel0 g) (pin0 g)
    cfg.height cur.log cur.board cur.key cur.marker cur.amount cur.first cur.second cur.graph
    cur.tape x y

def finish (h : Proof Δ (starts k g t)) (ok : Proof Δ (Inputs.passes (test k) i g))
    (data : Proof Δ (challengeAt k g i x y)) :
    Proof Δ (response k g i x y) := by
  have seen := prefixRow h ok (withinSelf i)
  have orig := Proof.conjRight (Proof.conjRight h)
  have h1 := Proof.conjRight data
  have h2 := Proof.conjRight h1
  have h3 := Proof.conjRight h2
  have h4 := Proof.conjRight h3
  have h5 := Proof.conjRight h4
  exact usePair (.conjLeft seen) (.conjLeft data) (.conjRight seen) (.conjLeft h1)
    (.conjLeft orig) (.conjLeft h2) (.conjLeft (.conjRight orig))
    (.conjLeft h3) (.conjLeft h4) (.conjLeft h5) (.conjRight h5)

def finishLaw (k : Nat) (g t i x y : Term n) :=
  Formula.imp (starts k g t)
    (.imp (Inputs.passes (test k) i g)
    (.imp (challengeAt k g i x y)
    (response k g i x y)))

set_option maxRecDepth 5000 in
def finishInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all
      (finishLaw k (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact finish
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
