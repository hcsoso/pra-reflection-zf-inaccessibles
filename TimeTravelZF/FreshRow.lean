import TimeTravelZF.FreshTests

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

namespace Fresh

structure Paths (q : Program 3) where
  cutPath : Includes cutRule q
  witnessPath : Includes witnessRule q
  keepPath : Includes keepRule q
  leafPath : Includes leafRule q

def derive {q : Program 3} (paths : Paths q) {g u l : Term n}
    (eq : Proof Δ (.eq u (imageOf Commute.targetLift g))) (ok : Proof Δ (provesAt q l u)) :
    Proof Δ (provesAt q (tree g u l) g) := by
  have e : Proof Δ (.eq (imageOf Commute.targetLift (push banks g)) (push banks u)) :=
    (imageCons Commute.targetLift banks g).eqTrans (mapTwo .nodeCode fixedBanks eq.symmEq)
  have h := transport (.refl _) (mapTwo .nodeCode (.refl bank) e) (keepIntro paths.keepPath ok)
  exact cut paths.cutPath
    (witnessIntro paths.witnessPath (presentHead banks g) h) (leafIntro paths.leafPath g)

end Fresh

def normalizedFresh {q : Program 3} (paths : Fresh.Paths q) (make : Program 3) :
    Constructor 4 make (normalized q) where
  derive := by
    intro m Γ p d g t a b x s scope live ok
    have child := freshInput (q := q) (.numeral 4) p d g t a b scope ok
    have eq := Fresh.lowerFresh (g := translated g) (l := hd a) (Proof.conjLeft (recover child))
    exact (normalizedEq q (.binary .nodeCode (.numeral 4) p) d g _ _).eqTrans
      (transport eq (.refl _) (Fresh.derive paths (Commute.liftContext scope) child))

def withFresh (extra : Program 3) :=
  withWitness (eitherP Fresh.keepRule (eitherP Fresh.leafRule extra))

def freshPaths (extra : Program 3) : Fresh.Paths (withFresh extra) :=
  ⟨logicalCut _,logicalMore (.first .here),logicalMore (.second (.first .here)),
    logicalMore (.second (.second (.first .here)))⟩

def freshMore {extra p : Program 3} (h : Includes p extra) : Includes p (withFresh extra) :=
  logicalMore (.second (.second (.second h)))

structure AfterFresh (extra : Program 3) where
  reflexive : Constructor 1 (.zero 3) (normalized (withFresh extra))
  substitution : Constructor 2 (.zero 3) (normalized (withFresh extra))
  axiomRow : Constructor 3 (.zero 3) (normalized (withFresh extra))
  instanceRow : Constructor 8 (.zero 3) (normalized (withFresh extra))

def freshRows {extra : Program 3} (more : AfterFresh extra) : rows (withFresh extra) :=
  witnessRows (extra := eitherP Fresh.keepRule (eitherP Fresh.leafRule extra))
    ⟨more.reflexive,more.substitution,more.axiomRow,normalizedFresh (freshPaths extra) _,more.instanceRow⟩

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
