import TimeTravelZF.LinkAppend

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

def encoded (r y z j b c u v pc l w xs : Term n) :
    Proof Δ (.eq (target (Annotation.encode y z j b c u v pc l w xs) r)
      (History.item (number r) (sourceF r) (site j v pc l w) u (context r) xs (notes r) (children r))) := by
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
  have identity := mapTwo .pairCode (Annotation.head e2) (mapTwo .pairCode (Annotation.head e6)
    (mapTwo .pairCode (Annotation.head e7) (mapTwo .pairCode (Annotation.head e8) (Annotation.head e9))))
  have data := mapTwo .pairCode (Annotation.head e5)
    (mapTwo .pairCode (.refl (context r)) (mapTwo .pairCode e10 (.refl (notes r))))
  exact mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode identity (mapTwo .pairCode data (.refl _))))

def movedEq (b u t r : Term n) : Proof Δ (.eq (target (moved b u t) r) (target t r)) :=
  encoded _ _ _ _ _ _ _ _ _ _ _ _

def label (N s g pc w l : Term n) :=
  site (markIndex N s g) (Birth.fresh N (Exit.start N s g)) pc l w

def add (N s g f ctx pc w xs l a refs log : Term n) :=
  snoc log (History.item (size log) f (label N s g pc w l) (Exit.page N s g) ctx xs a refs)

def freshEq (N s g f ctx pc w xs l a refs log : Term n) :
    Proof Δ (.eq (target (token N s g pc w xs l) (ref (size log) f ctx a refs))
      (History.item (size log) f (label N s g pc w l) (Exit.page N s g) ctx xs a refs)) := by
  let r := ref (size log) f ctx a refs
  have e0 := Proof.refl (Δ := Δ) r
  have e1 := Annotation.tail e0
  have e2 := Annotation.tail e1
  have e3 := Annotation.tail e2
  have data := mapTwo .pairCode (.refl (Exit.page N s g))
    (mapTwo .pairCode (Annotation.head e2) (mapTwo .pairCode (.refl xs) (Annotation.head e3)))
  exact (encoded _ _ _ _ _ _ _ _ _ _ _ _).eqTrans (mapTwo .pairCode (Annotation.head e0)
    (mapTwo .pairCode (Annotation.head e1)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode data (Annotation.tail e3)))))

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
