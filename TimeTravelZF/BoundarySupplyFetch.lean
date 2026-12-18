import TimeTravelZF.BoundarySupplySend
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

namespace Paste
open Travel.Birth (boundedEdge)
open Ledger.Seal
open Prefix.Check (paged rowValue trace)
variable {ar : Term n}

/-- Decode the saved board using the marker of this receiver. Neither a
page witness nor the shift amount is an input to the compiled operation. -/
def saved (k : Nat) (v receiver : Term n) :=
  let row := decode v
  let marker := Term.unary .pred (.binary (Machine.ordinary k) row.board (secondDot receiver))
  Env.get row.log (Return.tick marker)

def savedCode (k : Nat) : Program 2 := Inputs.Test.term (saved k (.var 0) (.var 1))

def savedEq (k : Nat) (v receiver : Term n) :
    Proof Δ (.eq (.binary (savedCode k) v receiver) (saved k v receiver)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (args v receiver) (saved k (.var 0) (.var 1))
  simp only [saved,decode,Env.get,Return.tick,secondDot,note,Cert.pointer,Cert.details,
    Track.Batch.noteAt,Annotation.markDot,fst,snd,hd,Term.subst_binary,Term.subst_unary,Term.subst] at h
  exact h

def fetch (link : Proof Δ (registered k N (decode v).log (decode v).board receiver u l A B c C D)) :
    Proof Δ (.eq (.binary (savedCode k) v receiver) u) := by
  have data := ChoiceBatch.unpack link
  have marker := (mapOne .pred data.marker).eqTrans (predSucc _)
  have tick := (mapOne Machine.Trip.tick marker).eqTrans (Reserve.stamp _ _ _ _)
  exact (savedEq k v receiver).eqTrans
    ((mapTwo getDefault (.refl _) tick).eqTrans (Inputs.value data.past))

def sendAt (k : Nat) : Program 3 :=
  sendCode.apply₂ (.proj 2) (Machine.Trip.count.apply₁ ((savedCode k).apply₂ (.proj 0) (.proj 1)))

def frameCodeAt (k : Nat) : Program 2 := Inputs.Test.term (frame k (.var 0) (.var 1))

def frameAt (k : Nat) : Program 3 :=
  (frameCodeAt k).apply₂ ((savedCode k).apply₂ (.proj 0) (.proj 1)) (.proj 2)

def frameEq (k : Nat) (u w : Term n) :
    Proof Δ (.eq (.binary (frameCodeAt k) u w) (frame k u w)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (args u w) (frame k (.var 0) (.var 1))
  simp only [frame,Env.packed,Env.obj,Env.nums,Travel.mapped,Merge.count,size,pair,fst,snd,
    Term.subst_binary,Term.subst_unary,Term.subst] at h
  exact h

def fetchAt (x : Term n)
    (link : Proof Δ (registered k N (decode v).log (decode v).board receiver u l A B c C D)) :
    Proof Δ (.eq (.app ((savedCode k).apply₂ (.proj 0) (.proj 1)) (triple v receiver x)) u) := by
  let ys := triple v receiver x
  exact (binaryComp (savedCode k) (.proj 0) (.proj 1) ys
    (.equation (.proj 0 ys)) (.equation (.proj 1 ys))).eqTrans (fetch link)

def emitFrame (w : Term n)
    (link : Proof Δ (registered k N (decode v).log (decode v).board receiver u l A B c C D)) :
    Proof Δ (.eq (.ternary (frameAt k) v receiver w) (frame k u w)) := by
  let ys := triple v receiver w
  exact (binaryComp (frameCodeAt k) _ (.proj 2) ys (fetchAt w link)
    (.equation (.proj 2 ys))).eqTrans (frameEq _ _ _)

def emitArgument (x : Term n)
    (link : Proof Δ (registered k N (decode v).log (decode v).board receiver u l A B c C D)) :
    Proof Δ (.eq (.ternary (sendAt k) v receiver x) (.binary sendCode x (Merge.count u))) := by
  let ys := triple v receiver x
  have e := (unaryComp Machine.Trip.count _ ys (fetchAt x link)).eqTrans (Merge.countEq u)
  exact binaryComp sendCode (.proj 2) _ ys (.equation (.proj 2 ys)) e

end Paste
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
