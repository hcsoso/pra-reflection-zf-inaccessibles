import TimeTravelZF.ArchiveRun

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past : Term n}

namespace Ledger
variable {book ann : Term n}

def changeRef (e : Proof Δ (.eq t x)) (ref : Proof Δ (refers book x k h ann)) :
    Proof Δ (refers book t k h ann) := by
  have e1 := mapOne .rightCode e
  have e2 := mapOne .rightCode e1
  have e3 := mapOne .rightCode e2
  have e4 := mapOne .rightCode e3
  have e5 := mapOne .rightCode e4
  have e6 := mapOne .rightCode e5
  have e7 := mapOne .rightCode e6
  have e8 := mapOne .rightCode e7
  have e9 := mapOne .rightCode e8
  have e10 := mapOne .rightCode e9
  exact ref.eqTrans (mapOne .succ (mapTwo .pairCode (mapOne .leftCode e5.symmEq)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode e10.symmEq (.refl _)))))

def encoded (y z j b c v pc l w : Term n)
    (ref : Proof Δ (Travel.slot book k (entry u h xs ann))) :
    Proof Δ (refers book (Annotation.encode y z j b c u v pc l w xs) k h ann) := by
  have e0 := Proof.refl (Δ := Δ) (Annotation.encode y z j b c u v pc l w xs)
  have e1 := Annotation.tail e0
  have e2 := Annotation.tail e1
  have e3 := Annotation.tail e2
  have e4 := Annotation.tail e3
  have e5 := Annotation.tail e4
  have e6 := Annotation.tail e5
  have e7 := Annotation.tail e6
  have e8 := Annotation.tail e7
  have e9 := Annotation.tail e8
  have e10 := Annotation.tail e9
  exact ref.eqTrans (mapOne .succ (mapTwo .pairCode (Annotation.head e5).symmEq
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode e10.symmEq (.refl _)))))

def carried (b u : Term n) (ref : Proof Δ (refers book t k h ann)) :
    Proof Δ (refers book (moved b u t) k h ann) :=
  encoded _ _ _ _ _ _ _ _ _ ref

def pushed (f g a : Term n) (ref : Proof Δ (refers book t k h ann)) :
    Proof Δ (refers book (pick (push f g) (push t a) f) k h ann) :=
  changeRef (value (newest _ _ _ _)) ref

def retained (hit : Proof Δ (mem ctx f)) (old : Proof Δ (Exit.selected g a f t))
    (ref : Proof Δ (refers book t k h ann)) :
    Proof Δ (refers book (pick ctx (Reindex.subset g ctx a) f) k h ann) :=
  changeRef (value (Reindex.retain hit old)) ref

def issued (N s g ctx xs a book pc w l : Term n) :
    Proof Δ (refers (insert N s g ctx xs a book) (token N s g pc w xs l) (size book) ctx a) :=
  encoded _ _ _ _ _ _ _ _ _ (latest _ _ _ _ _ _ _)

def newestRef (N s g ctx xs a book pc w l f : Term n) :
    Proof Δ (refers (insert N s g ctx xs a book)
      (pick (push (neg f) ctx) (push (token N s g pc w xs l) a) (neg f)) (size book) ctx a) :=
  pushed _ _ _ (issued _ _ _ _ _ _ _ _ _ _)

end Ledger

end TreeScan.Travel.Inputs.Archive

end TimeTravelZF.Aux.Replay.Numeric.Internal
