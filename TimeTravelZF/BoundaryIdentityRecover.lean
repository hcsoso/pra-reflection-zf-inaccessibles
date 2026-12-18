import TimeTravelZF.BoundaryIdentitySeal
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

namespace Identity
open Travel.Agreement.ProofTree.Depth
variable {T U V M O W X Y Z I : Term n}

variable {D₀ F₀ G₀ L₀ P₀ : Term n} {check : Program 3}

def recover (hx : Proof Δ (inBoard k u x)) (hy : Proof Δ (inBoard k b y))
    (first : Proof Δ (Return.ordinary k u x (dot i f t c h)))
    (same : Proof Δ (agree k u x b y)) :
    Proof Δ (Return.ordinary k b y (Command.atDot k b y)) := by
  let raw := Term.binary (Machine.ordinary k) b y
  have left := (Inputs.value (position hx)).eqTrans (ordinary first)
  have id := (leftField left).symmEq.eqTrans ((Proof.conjLeft same).eqTrans
    (mapOne .leftCode (Inputs.value (position hy))))
  refine Proof.impElim (zeroCases raw) (.impIntro (.impElim (.succNotZero (pair i f)) ?_))
  have z : Proof (Formula.eq raw .zero :: Δ) (.eq raw .zero) := assumeEq
  have fixedEq : Proof (Formula.eq raw .zero :: Δ) (.eq (atDot k y b) (fixed y)) :=
    (mapThree .ifZero z (.refl _) (.refl _)).eqTrans (zeroBranch _ _)
  exact (PRA.under _ id).eqTrans (leftField fixedEq)

def splitDot (a : Term n) : Proof Δ (.eq a (dot (fst a) (fst (snd a))
    (fst (snd (snd a))) (fst (snd (snd (snd a)))) (snd (snd (snd (snd a)))))) :=
  (PairRange.allPairs _).symmEq.eqTrans (mapTwo .pairCode (.refl _)
    ((PairRange.allPairs _).symmEq.eqTrans (mapTwo .pairCode (.refl _)
      ((PairRange.allPairs _).symmEq.eqTrans (mapTwo .pairCode (.refl _) (PairRange.allPairs _).symmEq)))))

def recovered (k : Nat) (b B D₀ F₀ L₀ P₀ : Term n) :=
  let a := Command.atDot k b B
  let rest := snd (snd (snd a))
  Formula.conj (Return.ordinary k b B (dot D₀ .zero F₀ (fst rest) (snd rest)))
    (Travel.slot L₀ (fst (snd (snd a))) P₀)

def recoverSeal (ok : Proof Δ (board k p b))
    (cert : Proof Δ (Regularity.sealAt check k N p b Z B T l o c h M O W U V D₀ F₀ G₀ L₀ P₀)) :
    Proof Δ (recovered k b B D₀ F₀ L₀ P₀) := by
  have domain := Proof.conjRight cert
  have roof := Proof.conjRight (.conjRight (.conjRight domain))
  have page := Proof.conjRight roof
  have image := Proof.conjRight (.conjRight page)
  have sets := Proof.conjRight (.conjRight (.conjRight (.conjRight image)))
  have stored := Proof.conjRight (.conjRight sets)
  have record := Proof.conjRight (.conjRight stored)
  have path := throughRoof ok (.conjLeft roof) (.conjLeft page) (.conjLeft image) (.conjLeft sets)
  have raw := recover (.conjLeft stored) (.conjLeft domain) (.conjLeft record) path
  have live := raw.eqTrans (mapOne .succ (splitDot _))
  have ids := openSeal ok cert live
  have level := Proof.conjLeft ids
  have flag := Proof.conjLeft (.conjRight ids)
  have time := Proof.conjLeft (.conjRight (.conjRight ids))
  exact .conjIntro (live.eqTrans (mapOne .succ (mapTwo .pairCode level.symmEq
    (mapTwo .pairCode flag.symmEq (mapTwo .pairCode time.symmEq (.refl _))))))
    (.conjRight (.conjRight (.conjRight ids)))

def unpackResult (k : Nat) (z t : Term n) :=
  let live := fst (fst t)
  let insert := snd (snd t)
  recovered k (fst (snd z)) (snd (fst live)) (fst (fst insert)) (snd (fst insert))
    (snd (snd z)) (snd (snd insert))

def recoverChecked (ok : Proof Δ (board k (snd (fst z)) (fst (snd z))))
    (cert : Proof Δ (Inputs.ok (Regularity.sealCode check k) z t)) :
    Proof Δ (unpackResult k z t) :=
  recoverSeal ok (Regularity.readSeal cert)

def recoverInPRA (check : Program 3) (k : Nat) : Proof (n := 0) []
    (.all (.all (.imp (board k (snd (fst (.var 1))) (fst (snd (.var 1))))
      (.imp (Inputs.ok (Regularity.sealCode check k) (.var 1) (.var 0))
        (unpackResult k (.var 1) (.var 0)))))) :=
  .allIntro (.allIntro (.impIntro (.impIntro
    (recoverChecked (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

end Identity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
