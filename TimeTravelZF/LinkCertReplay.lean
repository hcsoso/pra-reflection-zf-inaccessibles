import TimeTravelZF.LinkCertMove

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
def drawEntry (y k : Term n)
    (h : Proof Δ (row testRow (pair (Annotation.world N p s) w) f x c)) :
    Proof Δ (row testRow (pair (afterDraw N p s y k) w) f x c) := by
  have a := (Test.correct _ freeRow).take ((rowEq _ _ _ _ _).symmEq.eqTrans h)
  rw [instRow] at a
  have b := draw y k a
  rw [← instRow] at b
  exact (rowEq _ _ _ _ _).eqTrans ((Test.correct _ freeRow).give b)

def drawList (y k : Term n)
    (old : Proof Δ (covers (Annotation.world N p s) w ctx xs kids)) :
    Proof Δ (covers (afterDraw N p s y k) w ctx xs kids) :=
  build (.conjLeft old) (.conjLeft (.conjRight old))
    (.impIntro (drawEntry y k (atRow (PRA.under _ old) assumeEq)))

def annotations (c a : Term n) := push (note (lhs c)) (push (note (rhs c)) a)
def pointers (c refs : Term n) := push (pointer (lhs c)) (push (pointer (rhs c)) refs)
def trees (c kids : Term n) := push (lhs c) (push (rhs c) kids)

structure Supported (Δ : List (Formula n)) (driver : Program 4)
    (p i g s x ctx pc w xs a book log refs kids : Term n) where
  state : Verified Δ driver p i g s x ctx pc w xs a book log refs
  certs : Proof Δ (covers (Annotation.world ((source driver).budget p) p s)
    (pair log (size log)) ctx xs kids)

variable {driver : Program 4}
def Supported.start (driver : Program 4) (p : Term n) (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    let N := (source driver).budget p
    Supported Δ driver p .zero .zero (Anchor.initial N) (Reindex.root p) .zero
      .zero Reindex.emptyFrame .zero .zero .zero .zero .zero .zero :=
  ⟨Verified.start driver p ok,Inputs.initial _ _⟩

def Supported.unpack (old : Supported Δ driver p i g s x ctx pc w xs a book log refs kids)
    (en : Proof Δ (enabled unpackRule Replace.scanner x ctx)) :
    let d := argument x
    let c := pick ctx kids (tagTerm 9 d)
    Supported Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      (lhs x) (push (fst d) (push (snd d) ctx)) pc w (projected ctx xs d)
      (annotations c a) book log (pointers c refs) (trees c kids) := by
  have hit := memberBridge (Proof.conjLeft (Proof.conjRight (unpackElim en)))
  have drawn := drawList (index s g) .zero old.certs
  have pairOk := Proof.conjRight (split (lookup drawn hit))
  have L := read (Proof.conjLeft pairOk)
  have B := read (Proof.conjRight pairOk)
  have data := Annotation.draw (index s g) .zero old.state.run.state.checked.inputs
  have more := Inputs.extend (Inputs.extend data (Proof.conjLeft B)) (Proof.conjLeft L)
  have links := Inputs.extend (Inputs.extend old.state.run.active
    (Proof.conjLeft (Proof.conjRight B))) (Proof.conjLeft (Proof.conjRight L))
  exact ⟨(old.state.unpack en).finish more links,openList drawn hit⟩
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
