import TimeTravelZF.BoundaryTableNestedRetarget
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

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Term n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Restore
open ObjectWalk
open Ledger.Floyd (boardClosed)
open Track.Batch (changeRight)
open Cert.Vault.Correspondence (agreement)

def recode (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b))
    (rel : Proof Δ (relation s y v g f)) : Proof Δ (relation s y v b a) := by
  have cmp := Proof.conjLeft rel
  have num := Proof.conjLeft (Proof.conjRight rel)
  exact .conjIntro (Links.join (Links.formulaEq eg.symmEq) (Links.join cmp (Links.formulaEq ef)))
    (.conjIntro ((Cert.Vault.Frozen.codeEq (.refl (Env.nums y)) eg.symmEq).eqTrans
      (num.eqTrans (Cert.Vault.Frozen.codeEq (.refl (Env.nums v)) ef)))
      (rewriteJoint eg ef (.conjRight (.conjRight rel))))

def pairRelation (rel : Proof Δ (relation s y v (joinCode 9 f g) (joinCode 9 a b))) :
    Proof Δ (.conj (relation s y v f a) (relation s y v g b)) := by
  have cmp := Cert.ordered (Proof.conjLeft rel)
  have num := ProofTree.arithmeticPair (Proof.conjLeft (Proof.conjRight rel))
  have obj := Joint.both (Proof.conjRight (Proof.conjRight rel))
  exact .conjIntro (.conjIntro (.conjLeft cmp) (.conjIntro (.conjLeft num) (.conjLeft obj)))
    (.conjIntro (.conjRight cmp) (.conjIntro (.conjRight num) (.conjRight obj)))

def rebind (e : Proof Δ (.eq a x)) (d : Proof Δ (.eq b m))
    (old : Proof Δ (Joint.valid g f s x m)) : Proof Δ (Joint.valid g f s a b) :=
  .conjIntro (Pass.bindings e d (.conjLeft old))
    (Pass.bindings (mapTwo (Lists.transform (.proj 1)) e (.refl _))
      (mapTwo (Lists.transform (.proj 1)) d (.refl _)) (.conjRight old))

def objectRelation (rel : Proof Δ (relation s y v (tagTerm 10 g) (tagTerm 10 f)))
    (self : Proof Δ (Travel.Agreement.agrees s x x)) :
    Proof Δ (relation s (Env.extended false y x) (Env.extended false v x) g f) :=
  .conjIntro (Signature.unbind (.conjLeft rel))
    (.conjIntro (ProofTree.arithmeticObject _ _ (.conjLeft (.conjRight rel)))
      (rebind (.conjLeft (Env.extendEq false _ _)) (.conjLeft (Env.extendEq false _ _))
        (Joint.enter (.conjRight (.conjRight rel)) self)))

def numberRelation (x : Term n)
    (rel : Proof Δ (relation s y v (tagTerm 11 g) (tagTerm 11 f))) :
    Proof Δ (relation s (Env.extended true y x) (Env.extended true v x) g f) :=
  .conjIntro (Signature.unbindNumber (.conjLeft rel))
    (.conjIntro (Fusion.Form.openBoth _ (.conjLeft (.conjRight rel)))
      (rebind (.conjLeft (Env.extendEq true _ _)) (.conjLeft (Env.extendEq true _ _))
        (Joint.number (.conjRight (.conjRight rel)))))

end Restore
end Nested

end TableCopy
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
