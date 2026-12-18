import TimeTravelZF.BoundarySupplyScope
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

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

def childValue (T R f : Term n) := Inputs.pick (Links.context R) (Annotation.deps T) (neg f)

def pickFirst (f ctx a xs : Term n) :
    Proof Δ (.eq (Inputs.pick (TreeScan.push f ctx) (TreeScan.push a xs) f) a) :=
  (mapTwo getDefault (.refl _) (Exit.posHit ctx f)).eqTrans (Env.first _ _)

def chooseFirst (e : Proof Δ (.eq (Links.context R) (TreeScan.push (neg f) ctx)))
    (d : Proof Δ (.eq b (TreeScan.push a xs))) :
    Proof Δ (.eq (Inputs.pick (Links.context R) b (neg f)) a) :=
  (mapTwo getDefault d (mapTwo findSlot e (.refl _))).eqTrans (pickFirst _ _ _ _)

def headRef (log F f ctx ann kids t r : Term n) :=
  reference log F (TreeScan.push (neg f) ctx) (TreeScan.push t ann) (TreeScan.push r kids)

def first (log F f ctx ann kids t r x deps : Term n)
    (e : Proof Δ (.eq (Annotation.deps T) (TreeScan.push x deps))) :
    let R := headRef log F f ctx ann kids t r
    Proof Δ (.conj (mem (Links.context R) (neg f))
      (.conj (.eq (childValue T R f) x)
        (.conj (.eq (childNote R f) t) (.eq (childRef R f) r)))) := by
  let R := headRef log F f ctx ann kids t r
  have eq := Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) R))
  have c : Proof Δ (.eq (Links.context R) (TreeScan.push (neg f) ctx)) := Annotation.head eq
  have a := Annotation.tail eq
  exact .conjIntro ((mapTwo Lists.member c (.refl _)).eqTrans (Travel.memHead _ _))
    (.conjIntro (chooseFirst c e)
      (.conjIntro (chooseFirst c (Annotation.head a)) (chooseFirst c (Annotation.tail a))))

def payloadEq (y z j a d u v pc l w deps : Term n) :
    Proof Δ (.eq (Annotation.deps (Annotation.encode y z j a d u v pc l w deps)) deps) := by
  have e := Proof.refl (Δ := Δ) (Annotation.encode y z j a d u v pc l w deps)
  have e1 := Annotation.tail e
  have e2 := Annotation.tail e1
  have e3 := Annotation.tail e2
  have e4 := Annotation.tail e3
  have e5 := Annotation.tail e4
  have e6 := Annotation.tail e5
  have e7 := Annotation.tail e6
  have e8 := Annotation.tail e7
  have e9 := Annotation.tail e8
  have e10 := Annotation.tail e9
  exact e10

def chosenRow (T R f w m u l A B c C D : Term n) :=
  datum (Links.number R) f (childValue T R f) (childNote R f) (childRef R f) w m u l A B c C D

def selected (log F f ctx ann kids t r x deps w m u l A B c C D : Term n)
    (e : Proof Δ (.eq (Annotation.deps T) (TreeScan.push x deps))) :
    let R := headRef log F f ctx ann kids t r
    Proof Δ (.conj (mem (Links.context R) (neg f))
      (.eq (chosenRow T R f w m u l A B c C D)
        (datum (Links.number R) f x t r w m u l A B c C D))) := by
  have found := first log F f ctx ann kids t r x deps e
  have values := Proof.conjRight found
  have links := Proof.conjRight values
  exact .conjIntro (.conjLeft found) (mapTwo .pairCode (mapTwo .pairCode
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (.conjLeft values)))
    (mapTwo .pairCode (mapTwo .pairCode (.conjLeft links) (.conjRight links)) (.refl _))) (.refl _))

end Scope
end Dependencies
end Saved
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
