import TimeTravelZF.BoundaryTablePageService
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

open Travel (size)
open Copy
namespace Pages
open Support.Check (which demandAt)
open Support.Check.Origin (insertionFact emptyData leftHole rightHole)
variable {labels : Term n}

def sideTag : Bool → Nat
  | false => 3
  | true => 4

def sideHole (side : Bool) (c : Term n) := if side then rightHole c else leftHole c

def released (side : Bool) (N s labels t r : Term n) :=
  let w := Annotation.frame t
  let c := Support.Check.Scope.bodyOf w
  Formula.conj (demandAt N (fst s) (Annotation.page t) w .zero)
    (.conj (insertionFact N labels (sourceF r) c (Support.Check.Scope.argsOf w)
      (Exit.key w) (sideHole side c))
    (.conj (emptyData (context r) (Annotation.deps t) (notes r) (children r))
      (Mixed.guarded Support.Check.Scope.gate w (Links.target t r))))

def release (side : Bool) (pages : Proof Δ (Support.Check.valid N s log))
    (safe : Proof Δ (safeLog N labels log))
    (hit : Proof Δ (pointsTo log i f t r))
    (addr : Proof Δ (.eq (Annotation.left t) .zero))
    (tag : Proof Δ (.eq (which (Annotation.frame t)) (.numeral (sideTag side)))) :
    Proof Δ (released side N s labels t r) := by
  have read := Proof.impElim (Support.Check.fetch pages hit) addr
  have orig := Support.Check.Origin.fetch (.conjLeft safe) hit addr
  have src := Proof.conjRight (Proof.conjRight orig)
  have guard := Proof.impElim (.conjLeft (Mixed.fetch (.conjRight safe) hit)) addr
  have rest := Proof.conjIntro (Proof.conjLeft orig) guard
  cases side with
  | false =>
    exact .conjIntro (.impElim (.conjLeft read) tag)
      (.conjIntro (.impElim (.conjLeft src) tag) rest)
  | true =>
    exact .conjIntro (.impElim (.conjLeft (.conjRight read)) tag)
      (.conjIntro (.impElim (.conjLeft (.conjRight src)) tag) rest)

def zeroAddress (k : Nat) (N p b pc w v q A B c C D : Term n) :
    Proof Δ (.eq (Annotation.left (packetNote k v q (specialNote k N p b pc w) A B c C D)) .zero) := by
  let t := specialNote k N p b pc w
  have field := Support.Check.header (Δ := Δ) (Merge.image k v (keyDot t)) (Merge.image k v (markDot t))
    (Annotation.origin t) (newKey k v q A c C) (newKey k v q B c D)
    (Annotation.page t) (Annotation.pivot t) (counter t) (Annotation.left t)
    (Annotation.frame t) (Annotation.deps t)
  exact (Proof.conjLeft field).eqTrans (.conjLeft (Support.Check.header _ _ _ _ _ _ _ _ _ _ _))

def fromPacket (side : Bool) (pages : Proof Δ (valid k N src.log src.board log))
    (safe : Proof Δ (safeLog N labels log))
    (data : Proof Δ (copied k N src v q table log f (specialNote k N p b pc w)
      r w m u l A B c C D))
    (tag : Proof Δ (.eq (which w) (.numeral (sideTag side)))) :
    Proof Δ (released side N (snapshot k src.log src.board) labels
      (packetNote k v q (specialNote k N p b pc w) A B c C D) r) := by
  have info := Proof.conjRight (Proof.conjLeft data)
  have field := Proof.conjLeft (Proof.conjRight (Proof.conjRight info))
  exact release side pages safe (.conjLeft info) (zeroAddress _ _ _ _ _ _ _ _ _ _ _ _ _)
    ((mapOne .leftCode (mapOne .pred (mapOne .leftCode field))).eqTrans tag)

end Pages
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
