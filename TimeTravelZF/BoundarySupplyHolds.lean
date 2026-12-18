import TimeTravelZF.BoundarySupplyRows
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

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Cert (sent)
open Travel.Funding (required)

def holds (N table s log f x t r w m : Term n) :=
  Formula.conj (ticket N table s f x t)
    (.conj (pointsTo log (size log) f t r)
    (.conj (.eq (sourceF r) f)
    (.conj (.eq (Annotation.frame t) w)
      (ObjectWalk.Mixed.ready s t (Env.obj w) (Env.obj w) m))))

def compatibleZF (ok : Proof Δ (holds N (Reindex.tableAt p) s log f x t r w m)) :
    Proof Δ (Track.holds N p s log f x t r w m) :=
  .conjIntro (toZF (.conjLeft ok)) (.conjRight ok)

def issued (N table s log f y z j a d u v pc l w deps ctx ann kids : Term n) :=
  let t := Annotation.encode y z j a d u v pc l w deps
  let r := reference log f ctx ann kids
  holds N table s (append log t r) f (Travel.denial y z (dest l pc w) deps) t r w (Env.obj w)

def issue (log w deps ctx ann kids : Term n)
    (value : Proof Δ (useAt N table s y z j a d u v pc f l))
    (objects : Proof Δ (ObjectWalk.Mixed.exactRows s u a v (Env.obj w) (Env.obj w) (Env.obj w))) :
    Proof Δ (issued N table s log f y z j a d u v pc l w deps ctx ann kids) :=
  .conjIntro (construct w deps value) (.conjIntro (atEnd _ _ _ _ _ _)
    (.conjIntro (sourceEq _ _ _ _ _) (.conjIntro
      (.conjRight (Support.Check.header _ _ _ _ _ _ _ _ _ _ _))
      (.conjIntro (ObjectWalk.Mixed.onEncoded _ _ _ _ _ _ _ _ objects) (.refl _)))))

def extendLog (b : Term n) (ok : Proof Δ (holds N table s log f x t r w m)) :
    Proof Δ (holds N table s (Travel.snoc log b) f x t r w m) :=
  .conjIntro (.conjLeft ok) (.conjIntro (Mixed.laterHit b (.conjLeft (.conjRight ok)))
    (.conjRight (.conjRight ok)))

def draw (y i : Term n) (ok : Proof Δ (holds N table s log f x t r w m)) :
    Proof Δ (holds N table (Travel.Birth.output N s y (.unary .succ i)) log f x t r w m) := by
  have tick := Proof.conjLeft ok
  have val := Proof.conjRight tick
  have tail := Proof.conjRight ok
  have src := Proof.conjRight tail
  have frame := Proof.conjRight src
  exact .conjIntro (.conjIntro (.conjLeft tick) (.conjIntro (.conjLeft val)
    (Cert.Vault.Special.preserve _ _ (.conjRight val))))
    (.conjIntro (.conjLeft tail) (.conjIntro (.conjLeft src) (.conjIntro (.conjLeft frame)
      (ObjectWalk.Mixed.later _ _ _ (.conjRight frame)))))

def carry (call : Proof Δ (useAt N table s y z j a d u v key f l))
    (arg : Proof Δ (ticket N table s h x t))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) :
    Proof Δ (ticket N table (Travel.result s a d u v j z) h (sent j x) (Inputs.Archive.moved a u t)) := by
  have caller := Denials.unpack (Proof.conjLeft (.conjRight call))
  have old := Proof.conjRight arg
  have next := Denials.carry d u v j z (Proof.conjLeft (.conjRight old))
    (extendBound caller.creditBound (incBound sub))
  have data := (mapTwo sendCode (Proof.conjLeft arg) (Proof.conjLeft (.conjLeft call)).symmEq).eqTrans
    (Env.sendSaved _ _ _ _ _)
  have value := construct (Annotation.frame t) (Annotation.deps t)
    (p := table) (idxPC := Annotation.counter t) (l := Annotation.left t) (.conjIntro (.conjLeft old) next)
  exact .conjIntro (data.eqTrans (.conjLeft value)) (.conjRight value)

def move (ok : Proof Δ (holds N table s log h x t r w m))
    (call : Proof Δ (useAt N table s y z j a d u v key f l))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) :
    Proof Δ (holds N table (Travel.result s a d u v j z) log h (sent j x) (Inputs.Archive.moved a u t) r w
      (Travel.shift m (Travel.width u))) := by
  have hit := Proof.conjLeft (.conjRight ok)
  have src := Proof.conjRight (.conjRight ok)
  have frame := Proof.conjRight src
  have e := Support.Check.header (Δ := Δ) (Travel.plus (Travel.width u) (Annotation.keyDot t))
    (Travel.plus (Travel.width u) (Annotation.markDot t)) (Annotation.origin t)
    (Travel.copy (Annotation.keyData t) (Travel.width u) (Travel.cap a))
    (Travel.copy (Annotation.markData t) (Travel.width u) (Travel.cap a)) (Annotation.page t) (Annotation.pivot t)
    (Annotation.counter t) (Annotation.left t) (Annotation.frame t) (Annotation.deps t)
  exact .conjIntro (carry call (.conjLeft ok) sub) (.conjIntro
    (.conjIntro (.conjLeft hit) (.conjIntro
      ((Proof.conjLeft (.conjRight hit)).eqTrans (mapOne .succ (Links.movedEq _ _ _ _).symmEq))
      (.conjRight (.conjRight hit))))
    (.conjIntro (.conjLeft src) (.conjIntro ((Proof.conjRight e).eqTrans (.conjLeft frame))
      (ObjectWalk.Mixed.copied _ _ _ _ _ _ (.conjRight frame)))))

end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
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
