import TimeTravelZF.LinkVaultSpecialSupportCheckSourceState

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Special
variable {frame deps kind key : Term n}
namespace Support
open Birth
namespace Check
namespace Origin
variable {labels shelf zs : Term n}
structure Answer (Δ : List (Formula n)) (N s f t r hole c b : Term n) where
  frame : Proof Δ (Scope.shape (Annotation.frame t))
  empty : Proof Δ (emptyData (context r) (Annotation.deps t) (notes r) (children r))
  source : Proof Δ (.eq (sourceF r) hole)
  caller : Proof Δ (compatible f hole)
  paid : Proof Δ (Internal.lower N (required hole))
  credit : Proof Δ (Internal.lower N (charge c))
  page : Returned Δ N s t b

def complete (sc : Proof Δ (Scope.shape (Annotation.frame t)))
    (empty : Proof Δ (emptyData (context r) (Annotation.deps t) (notes r) (children r)))
    (eq : Proof Δ (.eq (sourceF r) h))
    (hit : Proof Δ (pointsTo log k f t r)) (paid : Proof Δ (Internal.lower N (required (sourceF r))))
    (credit : Proof Δ (Internal.lower N (charge c))) (ret : Returned Δ N s t b) :
    Answer Δ N s f t r h c b :=
  ⟨sc,empty,eq,Links.join (.conjRight (.conjRight hit)) (formulaEq eq),
    replaceBound (.refl _) (mapOne .succ (mapOne gradeCode eq)) paid,credit,ret⟩

def stamped (labels t : Term n) :=
  let w := Annotation.frame t
  Travel.slot labels (Exit.key w) (label (Scope.bodyOf w) (Scope.argsOf w))

structure Side (Δ : List (Formula n)) (N s labels f t r hole : Term n) where
  reply : Answer Δ N s f t r hole (Scope.bodyOf (Annotation.frame t)) .zero
  entry : Proof Δ (stamped labels t)

def sameStamp (L : Proof Δ (stamped labels t)) (R : Proof Δ (stamped labels u))
    (eq : Proof Δ (.eq (Exit.key (Annotation.frame t)) (Exit.key (Annotation.frame u)))) :
    Proof Δ (.conj (.eq (Scope.bodyOf (Annotation.frame t)) (Scope.bodyOf (Annotation.frame u)))
      (.eq (Scope.argsOf (Annotation.frame t)) (Scope.argsOf (Annotation.frame u)))) := by
  have e := (Inputs.value L).symmEq.eqTrans ((mapTwo getDefault (.refl labels) eq).eqTrans (Inputs.value R))
  have pairEq := (tailEq _ _).symmEq.eqTrans ((mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _))
  exact .conjIntro ((pairFields.left _ _).symmEq.eqTrans (Annotation.head pairEq))
    ((pairFields.right _ _).symmEq.eqTrans (Annotation.tail pairEq))

variable (old : State Δ N p s book log vault shelf labels)
include old

def State.left (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 3)) :
    Side Δ N s labels f t r (leftHole (Scope.bodyOf (Annotation.frame t))) := by
  have src := fetch old.trace.rows hit (Proof.conjLeft tag)
  have info := Proof.conjRight src
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight info)) (Proof.conjRight tag)
  exact ⟨complete (Scope.shapeAt old.archive hit (.conjLeft tag)) (.conjLeft src)
    (.conjLeft h) hit (.conjLeft info) (.conjLeft (.conjRight h))
    (readLeft old.archive.pages hit (.conjLeft tag) (.conjRight tag)),.conjRight (.conjRight h)⟩

def State.right (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 4)) :
    Side Δ N s labels f t r (rightHole (Scope.bodyOf (Annotation.frame t))) := by
  have src := fetch old.trace.rows hit (Proof.conjLeft tag)
  have info := Proof.conjRight src
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight info))) (Proof.conjRight tag)
  exact ⟨complete (Scope.shapeAt old.archive hit (.conjLeft tag)) (.conjLeft src)
    (.conjLeft h) hit (.conjLeft info) (.conjLeft (.conjRight h))
    (readRight old.archive.pages hit (.conjLeft tag) (.conjRight tag)),.conjRight (.conjRight h)⟩

def State.collection (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 5)) :
    let w := Annotation.frame t
    let arg := Scope.bodyOf w
    Answer Δ N s f t r (colHole (fst arg) (snd arg)) (snd arg) .one ×
      Proof Δ (Travel.slot (Scope.argsOf w) (fst arg) (chosen w)) := by
  have src := fetch old.trace.rows hit (Proof.conjLeft tag)
  have info := Proof.conjRight src
  have h := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight info))) (Proof.conjRight tag)
  have sc := Scope.shapeAt old.archive hit (Proof.conjLeft tag)
  exact ⟨complete sc (.conjLeft src) (.conjLeft h) hit (.conjLeft info) (.conjRight h)
    (readCollection old.archive.pages hit (.conjLeft tag) (.conjRight tag)),Scope.selection sc (.conjRight tag)⟩
end Origin
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
