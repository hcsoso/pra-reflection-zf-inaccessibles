import TimeTravelZF.BoundaryTableNestedPathInduction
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
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

def liveTree (k : Nat) (N ctx cs f : Term n) :=
  let z := selectedKey ctx cs f
  Right.run k (saved z) (trip N z) (Inputs.pick ctx cs f)

def liveOwner (k : Nat) (ctx cs f : Term n) :=
  Right.moved k (saved (selectedKey ctx cs f)) (owner (Inputs.pick ctx cs f))

def target (ctx cs f : Term n) := ProofTree.Context.resume (note (selectedKey ctx cs f))

def returnedTree (k : Nat) (N ctx cs f : Term n) :=
  let c := liveTree k N ctx cs f
  Path.Retain.rebuild .zero (target ctx cs f) (source (selectedKey ctx cs f))
    (ProofTree.Move.proofAt c) c .zero (liveOwner k ctx cs f) f

def restored (k : Nat) (driver : Program 3) (g i table log bound ctx cs f : Term n) :=
  let z := selectedKey ctx cs f
  let N := (header g).budget
  let dst := here k driver g (.unary .succ i)
  let c := liveTree k N ctx cs f
  let out := returnedTree k N ctx cs f
  Formula.conj (archived k N table dst.log dst.board log bound
    (target ctx cs f) (source z) (ProofTree.Move.proofAt c) out)
    (.eq (Cert.pointer out) (Cert.pointer c))

def resumeFrame (pc : Term n) (rel : Proof Δ (Restore.relation s y w f F)) :
    Proof Δ (Restore.relation s y (Exit.branch pc w) f F) := by
  have eq := ProofTree.Context.branchEnv (Δ := Δ) pc w
  have arith := (Proof.conjLeft (Proof.conjRight rel)).eqTrans
    (Cert.Vault.Frozen.codeEq (Proof.conjRight eq).symmEq (.refl _))
  exact .conjIntro (.conjLeft rel) (.conjIntro arith
    (Restore.rebind (.refl _) (.conjLeft eq) (.conjRight (.conjRight rel))))

def returnProof (old : Proof Δ (active k driver g i table log bound y ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f))) (hit : Proof Δ (mem ctx f))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs f)))))
    (checked : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (now : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i)
      (request (note (selectedKey ctx cs f)) (source (selectedKey ctx cs f)))))
    (le : Proof Δ (Internal.lower (here k driver g i).grade (Denials.rank f))) :
    let z := selectedKey ctx cs f
    Proof Δ (.conj (result k driver g i table z)
      (restored k driver g i table log bound ctx cs f)) := by
  have done := clash old deny hit nz checked now cmd le
  have eq := Restore.atClash old deny hit (Proof.conjLeft done)
  have rel := resumeFrame (counter (note (selectedKey ctx cs f))) (Proof.conjRight eq)
  exact .conjIntro (.conjLeft done) (.conjIntro
    (Path.Retain.PhysicalReturn.rebuildValid (.conjIntro (.conjLeft eq) rel) (.conjRight done))
    (Path.Retain.samePacket _ _ _ _ _ _ _ _))

def returnLaw (k : Nat) (driver : Program 3) (g i table log bound y ctx xs cs f : Term n) :=
  let z := selectedKey ctx cs f
  Formula.imp (active k driver g i table log bound y ctx xs cs)
    (.imp (mem ctx (Exit.neg f))
    (.imp (mem ctx f)
    (.imp (nonzeroTerm (Annotation.left (note z)))
    (.imp (Inputs.passes (checkCode k (compile k driver)) i g)
    (.imp (current k (compile k driver) g i)
    (.imp (.eq (inputAt k driver g i) (request (note z) (source z)))
    (.imp (Internal.lower (here k driver g i).grade (Denials.rank f))
      (.conj (result k driver g i table z)
        (restored k driver g i table log bound ctx cs f)))))))))

def restoreInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all (returnLaw k driver
      (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))) := by
  repeat apply Proof.allIntro
  unfold returnLaw
  repeat apply Proof.impIntro
  exact returnProof (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) assumeEq


end Shelf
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
