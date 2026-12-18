import TimeTravelZF.BoundaryHistoryRow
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

variable {cfg : Header n} {src dst : Row n}

def setBoard (old : Proof Δ (ready k cfg src)) (eq : Proof Δ (.eq src.board b)) :
    Proof Δ (ready k cfg { src with board := b }) :=
    transfer (src := src) (dst := { src with board := b }) (.conjIntro (.refl _) (.conjIntro eq.symmEq
      (.conjIntro (.refl _) (.conjIntro (.refl _) (.conjIntro (.refl _) (.conjIntro (.refl _) (.conjIntro (.refl _) (.conjIntro (.refl _) (.conjIntro (.refl _) (.conjIntro (.refl _) (.refl _))))))))))) old

def drawnRow (k : Nat) (cfg : Header n) (src : Row n) (d g m r s a i f x : Term n) : Row n :=
  let b := chargedBody d g m r s
  { src with
    log := savedPage src.log b
    board := afterBirth k cfg.budget src.log b .zero (tag i f x)
    tape := addMove k src.tape .draw (cell a .zero) }

def drawing (k : Nat) (cfg : Header n) (src dst : Row n) (d g m r s a i f x : Term n) :=
  Formula.conj (.eq src.board (chargedBody d g m (.unary .succ r) s))
    (.conj (.eq (.binary (Machine.plan k) (chargedBody d g m r s) a) (.unary .succ (tag i f x)))
      (matchesRow dst (drawnRow k cfg src d g m r s a i f x)))

def drawStep (old : Proof Δ (ready k cfg src)) (ok : Proof Δ (drawing k cfg src dst d g m r s a i f x)) :
    Proof Δ (ready k cfg dst) := by
  have pre := setBoard old (.conjLeft ok)
  have step := drawOne (.conjLeft pre) (.conjLeft (.conjRight ok))
  have data := changeControl (pair r s) (unpack (.conjRight pre))
  exact transfer (.conjRight (.conjRight ok)) (.conjIntro step (pack (birth .zero i f x data)))

/-- The two roofs are born in a single draw. The second birth sees
the first on its saved page and the machine marks their pair. -/
def pairRow (k : Nat) (cfg : Header n) (src : Row n) (d g m r s a : Term n) : Row n :=
  let b := chargedBody d g m r s
  { src with
    log := Series.logAt k cfg.budget src.log b a 2
    board := Series.body k cfg.budget src.log b a 2
    tape := Series.tapeAt k src.tape a 2 }

def pairing (k : Nat) (cfg : Header n) (src dst : Row n) (d g m r s a : Term n) :=
  Formula.conj (.eq src.board (chargedBody d g m (.unary .succ r) s))
    (.conj (Internal.lower (.numeral k) a)
      (matchesRow dst (pairRow k cfg src d g m r s a)))

def eitherDraw (k : Nat) (cfg : Header n) (src dst : Row n) (d g m r s a i f x : Term n) :=
  Formula.imp (drawing k cfg src dst d g m r s a i f x).neg
    (pairing k cfg src dst d g m r s a)

def pairStep (old : Proof Δ (ready k cfg src)) (ok : Proof Δ (pairing k cfg src dst d g m r s a)) :
    Proof Δ (ready k cfg dst) := by
  have pre := setBoard old (.conjLeft ok)
  have done := Reserve.draw 1 (.conjLeft pre) (.conjLeft (.conjRight ok)) (.conjRight pre)
  exact transfer (.conjRight (.conjRight ok)) (.conjRight done)

def anyDraw (old : Proof Δ (ready k cfg src))
    (ok : Proof Δ (eitherDraw k cfg src dst d g m r s a i f x)) :
    Proof Δ (ready k cfg dst) :=
  casesOf ok (drawStep (PRA.under _ old) (.logical (.premise .zero)))
    (pairStep (PRA.under _ old) (.logical (.premise .zero)))

def resetRow (k : Nat) (cfg : Header n) (src : Row n) (d g m x : Term n) : Row n :=
  { src with
    board := chargedBody d g m cfg.budget (.unary .succ x)
    tape := addMove k src.tape .descend x }

def descending (k : Nat) (cfg : Header n) (src dst : Row n) (d g m s x : Term n) :=
  Formula.conj (.eq src.board (Target.body d g m s))
    (.conj (.eq (.ternary (Machine.descendCode k) cfg.budget (pair src.log src.board) x)
      (.unary .succ (Target.board src.log d g m cfg.budget (.unary .succ x))))
      (matchesRow dst (resetRow k cfg src d g m x)))

def descendStep (old : Proof Δ (ready k cfg src)) (ok : Proof Δ (descending k cfg src dst d g m s x)) :
    Proof Δ (ready k cfg dst) := by
  have pre := setBoard old (.conjLeft ok)
  have step := Permanent.advance .descend (.conjLeft old) (.conjLeft (.conjRight ok))
  exact transfer (.conjRight (.conjRight ok)) (.conjIntro step
    (pack (changeControl (pair cfg.budget (.unary .succ x)) (unpack (.conjRight pre)))))

def returned (k : Nat) (src : Row n) (x y s r a d v g H : Term n) : Row n :=
  let q := fields a d g r y
  ⟨src.log, output k v src.board q, image k v src.key, image k v src.marker,
    remaining src.amount q, translated k v src.first, translated k v src.second,
    image k v src.domain, image k v src.graph, H, firstTape k src.tape x y s r⟩

def returning (k : Nat) (cfg : Header n) (src dst : Row n) (x y s r a d v g w : Term n) :=
  Formula.conj (mem (companions src.board) (pair x y))
    (.conj (Return.ordinary k src.board x a)
    (.conj (Return.ordinary k src.board s d)
    (.conj (.eq (.unary Machine.Trip.flag d) .one)
    (.conj (slot src.log (Return.tick d) v)
    (.conj (Return.ordinary k v r g)
    (.conj (slot (Return.history d) r w)
    (.conj (.eq (Return.credit g) cfg.budget)
    (.conj (Return.same src.board w x)
    (.conj (.eq (Return.tick g) (Return.tick a))
    (.conj (Internal.lower (Return.credit a) (.unary .succ dst.grade))
    (.conj (Internal.lower src.grade dst.grade) (matchesRow dst (returned k src x y s r a d v g dst.grade)))))))))))))

def returnStep (old : Proof Δ (ready k cfg src))
    (ok : Proof Δ (returning k cfg src dst x y s r a d v g w)) :
    Proof Δ (ready k cfg dst) := by
  have h1 := Proof.conjRight ok
  have h2 := Proof.conjRight h1
  have h3 := Proof.conjRight h2
  have h4 := Proof.conjRight h3
  have h5 := Proof.conjRight h4
  have h6 := Proof.conjRight h5
  have h7 := Proof.conjRight h6
  have h8 := Proof.conjRight h7
  have h9 := Proof.conjRight h8
  have h10 := Proof.conjRight h9
  have h11 := Proof.conjRight h10
  have result := perform (.conjLeft old) (.conjLeft ok) (.conjLeft h1) (.conjLeft h2)
    (.conjLeft h3) (.conjLeft h4) (.conjLeft h5) (.conjLeft h6) (.conjLeft h7)
    (.conjLeft h8) (.conjLeft h9) (.conjRight old) (.conjLeft h10) (.conjLeft h11)
  exact transfer (.conjRight h11) (.conjRight result)

/-- The same command word can be decoded in each branch. A passing
branch checks the actual move and every resulting register. -/
def transition (k : Nat) (cfg : Header n) (src dst : Row n) (t : Term n) :=
  Formula.imp (eitherDraw k cfg src dst (fst (fst (fst t)))
      (snd (fst (fst t)))
      (fst (snd (fst t)))
      (snd (snd (fst t)))
      (fst (fst (snd t)))
      (snd (fst (snd t)))
      (fst (snd (snd t)))
      (fst (snd (snd (snd t))))
      (snd (snd (snd (snd t))))).neg
    (.imp (descending k cfg src dst (fst (fst t)) (snd (fst t)) (fst (snd t)) (fst (snd (snd t))) (snd (snd (snd t)))).neg
      (returning k cfg src dst (fst (fst (fst t)))
        (snd (fst (fst t)))
        (fst (snd (fst t)))
        (snd (snd (fst t)))
        (fst (fst (snd t)))
        (snd (fst (snd t)))
        (fst (snd (snd t)))
        (fst (snd (snd (snd t))))
        (snd (snd (snd (snd t))))))

def other (old : Proof Δ (ready k cfg src))
    (ok : Proof Δ (.imp (descending k cfg src dst d g m c j).neg
      (returning k cfg src dst x y s r a A v B w))) :
    Proof Δ (ready k cfg dst) :=
  casesOf ok (descendStep (PRA.under _ old) (.logical (.premise .zero)))
    (returnStep (PRA.under _ old) (.logical (.premise .zero)))

def next (old : Proof Δ (ready k cfg src)) (ok : Proof Δ (transition k cfg src dst t)) :
    Proof Δ (ready k cfg dst) :=
  casesOf ok (anyDraw (PRA.under _ old) (.logical (.premise .zero)))
    (other (PRA.under _ old) (.logical (.premise .zero)))

end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
