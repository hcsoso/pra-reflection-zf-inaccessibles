import TimeTravelZF.LinkVaultGuardArchive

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
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
def frameEq (y z j b c u v pc l w xs : Term n) :
    Proof Δ (.eq (Annotation.frame (Annotation.encode y z j b c u v pc l w xs)) w) := by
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
  exact Annotation.head e9

def codeEq (e : Proof Δ (.eq (Env.nums w) (Env.nums v))) (h : Proof Δ (.eq f x)) :
    Proof Δ (.eq (numeric w f) (numeric v x)) :=
  mapTwo (Library.Partial.Walk.run true) h e

def issue (N s g f ctx pc w xs l a refs log : Term n) :
    Proof Δ (row test w (neg f) (token N s g pc w xs l) (ref (size log) f ctx a refs)) := by
  have fr : Proof Δ (.eq (Annotation.frame (token N s g pc w xs l)) w) :=
    frameEq _ _ _ _ _ _ _ _ _ _ _
  have src : Proof Δ (.eq (sourceF (ref (size log) f ctx a refs)) f) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  exact give (.impIntro (PRA.under _ (codeEq (mapOne .rightCode (mapOne bindings fr.symmEq))
    ((tailEq _ _).eqTrans src.symmEq))))

def cut (N s g f pc xs l : Term n) (ok : Proof Δ (live w ctx a refs)) (old : Proof Δ (saved log)) :
    Proof Δ (.conj (live w (push (neg f) ctx) (push (token N s g pc w xs l) a)
      (push (ref (size log) f ctx a refs) refs)) (saved (add N s g f ctx pc w xs l a refs log))) :=
  .conjIntro (.conjIntro (Library.Eval.denied (.conjLeft ok) f)
    (Inputs.extend (.conjRight ok) (issue _ _ _ _ _ _ _ _ _ _ _ _))) (store _ _ _ _ _ _ _ old ok)

def branchNumbers (pc w : Term n) :
    Proof Δ (.eq (Env.nums (Exit.branch pc w)) (Env.nums w)) := by
  have e := Exit.branchEq (Δ := Δ) pc w
  exact mapOne .rightCode ((Env.bindingsEq _).eqTrans
    (Annotation.tail (Annotation.tail (Annotation.tail e))))

def reframe (eq : Proof Δ (.eq (Env.nums v) (Env.nums w))) (old : Proof Δ (row test w f t r)) :
    Proof Δ (row test v f t r) := by
  refine give (.impIntro ?_)
  exact (PRA.under _ (codeEq eq (.refl (tl f)))).eqTrans
    (.impElim (PRA.under _ (take old)) assumeEq)

def moveRows (eq : Proof Δ (.eq (Env.nums v) (Env.nums w)))
    (old : Proof Δ (aligned test w ctx a refs)) : Proof Δ (aligned test v ctx a refs) :=
  Inputs.build (.conjLeft old) (.conjLeft (.conjRight old))
    (.impIntro (reframe (PRA.under _ eq) (atRow (PRA.under _ old) assumeEq)))
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
