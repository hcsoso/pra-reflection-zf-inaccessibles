import TimeTravelZF.BoundaryTableCopyLink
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
variable {src₀ dst₀ : Row n}

def special (table pc w : Term n) (len : Proof Δ (.eq (Travel.width u) (.unary .succ j)))
    (live : Proof Δ (Denials.live N s x z j a d u v f)) :
    Proof Δ (ByTable.ticket N table s f (Travel.denial x z w .zero)
      (Annotation.encode x z j a d u v pc .zero w .zero)) := by
  have eq := mapTwo .nodeCode (Proof.refl (Δ := Δ) (.numeral 6))
    (mapTwo .pairCode (.refl x) (mapTwo .pairCode (.refl z)
      (mapTwo .pairCode (destZero pc w) (.refl .zero))))
  have value := construct (p := table) (idxPC := pc) (l := .zero) w .zero (.conjIntro len
    (.conjIntro (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (.refl .zero)))) live))
  exact .conjIntro (eq.symmEq.eqTrans (.conjLeft value)) (.conjRight value)

def specialRef (log f : Term n) := Links.ref (size log) f .zero .zero .zero

def specialNote (k : Nat) (N p b pc w : Term n) :=
  let x := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  let a := roof (time k N p b .zero 0) N (indices x)
  let d := roof (time k N p b .zero 1) N (indices z)
  Annotation.encode x z x a d (Prefix.Check.body k (Series.body k N p b .zero 1))
    a pc .zero w .zero

def specialValue (k : Nat) (N p b w : Term n) :=
  Travel.denial (Series.handle k N p b .zero 0) (Series.handle k N p b .zero 1) w .zero

def issuedAt (k : Nat) (N : Term n) (dst : Row n) (table log f p b pc w : Term n) :=
  let x := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  let note := specialNote k N p b pc w
  let ref := specialRef log f
  registered k N dst table (append log note ref) f (specialValue k N p b w)
    note ref w (Env.obj w) (Series.body k N p b .zero 1) .zero
    (time k N p b .zero 0) (time k N p b .zero 1) N (indices x) (indices z)

def issue (table log pc : Term n)
    (fresh : Proof Δ (ChoiceBatch.fresh k N p b .zero dst₀.log dst₀.board 0))
    (diag : Proof Δ (Color.Checked.diagonal (snapshot k dst₀.log dst₀.board)))
    (early : Proof Δ (Env.live (Series.handle k N p b .zero 0) (Env.obj w)))
    (funds : Proof Δ (Internal.lower N (required f))) :
    Proof Δ (issuedAt k N dst₀ table log f p b pc w) := by
  have len := Series.next (Δ := Δ) k N p b .zero 0
  have hist := (mapOne Lists.indices len).eqTrans (Travel.Birth.rangeNext _)
  have link := ChoiceBatch.unpack fresh
  have live := liveAt link (.refl _) hist funds
  have value := special table pc w ((pageSize (pairFields.left _ _)).eqTrans len) live
  have objects := freshRows fresh diag early
  exact .conjIntro (.conjIntro value (.conjIntro (atEnd _ _ _ _ _ _)
    (.conjIntro (sourceEq _ _ _ _ _) (.conjIntro
      (.conjRight (Support.Check.header _ _ _ _ _ _ _ _ _ _ _))
      (.conjIntro (ObjectWalk.Mixed.onEncoded _ _ _ _ _ _ _ _ objects) (.refl _))))))
    (encodedRegistration _ _ _ _ _ _ _ _ link)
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
