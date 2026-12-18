import TimeTravelZF.BoundaryTableCut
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

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

namespace RoofStep

variable {α υ : Nat} {child : Aux.Tree} {bs : List Bool} {env : Term n}
open Command (witnessSite higherBody)

open Positive.FirstCut (continueAt)
variable {cursorCode objectsCode : Program 3}

open Prefix.Check (paged)
open Ledger.Seal

open Regularity
open Ledger.Facts (pt)
variable {α₀ υ₀ : Nat}

open Paste.Route
open ObjectWalk (pairElim)

namespace Higher
open Aux.Boundary (higher localRoofs withHigher)

namespace Direct
open ByTable (checks)

namespace Waiting
variable {dst : Row n}

def extendChecks (b : Term n) (old : Proof Δ (checks N q (snapshot k p u) log w ctx xs cs)) :
    Proof Δ (checks N q (snapshot k (savedPage p b) u) log w ctx xs cs) := by
  refine ByTable.keep ?_ ?_ ?_ old
  · simp only [Preserve.riseSnapshot,Control.riseSaved]
    exact Saved.appendLink _ _ _ _ _
  all_goals simp only [Preserve.riseSnapshot,Control.riseSaved]; exact Saved.unchanged _ _ _ _

def held (k : Nat) (N q p u log w ctx xs cs : Term n) :=
  ByTable.checks N q (snapshot k p u) log w ctx xs cs

def change (e : Proof Δ (.eq P p)) (old : Proof Δ (held k N q p u log w ctx xs cs)) :
    Proof Δ (held k N q P u log w ctx xs cs) :=
  Direct.move (Paste.viewEq k e (.refl u)) old

def restored (old : Proof Δ (held k N q src.log u log w ctx xs cs))
    (ok : Proof Δ (History.returning k cfg src dst x y s r a d v g z)) :
    Proof Δ (held k N q dst.log u log w ctx xs cs) := by
  have q := Proof.conjRight (.conjRight (.conjRight (.conjRight ok)))
  have h := Proof.conjRight (.conjRight (.conjRight (.conjRight q)))
  have row := Proof.conjRight (.conjRight (.conjRight (.conjRight h)))
  exact change (Proof.conjLeft row) old

def other (old : Proof Δ (held k N q src.log u log w ctx xs cs))
    (ok : Proof Δ (.imp (descending k cfg src dst d g m c j).neg
      (History.returning k cfg src dst x y s r a A v B z))) :
    Proof Δ (held k N q dst.log u log w ctx xs cs) := by
  refine casesOf ok ?_ (restored (PRA.under _ old) (.logical (.premise .zero)))
  have hit : Proof (descending k cfg src dst d g m c j :: Δ)
      (descending k cfg src dst d g m c j) := .logical (.premise .zero)
  have eq := Proof.conjLeft (Proof.conjRight (.conjRight hit))
  exact change eq (PRA.under _ old)

def drawn (old : Proof Δ (held k N q src.log u log w ctx xs cs))
    (ok : Proof Δ (drawing k cfg src dst d g m r s a i f x)) :
    Proof Δ (held k N q dst.log u log w ctx xs cs) :=
  change (Proof.conjLeft (.conjRight (.conjRight ok))) (extendChecks (chargedBody d g m r s) old)

def paired (old : Proof Δ (held k N q src.log u log w ctx xs cs))
    (ok : Proof Δ (pairing k cfg src dst d g m r s a)) :
    Proof Δ (held k N q dst.log u log w ctx xs cs) := by
  let b := chargedBody d g m r s
  let U := Series.body k cfg.budget src.log b a 1
  have eq := Proof.conjLeft (Proof.conjRight (.conjRight ok))
  exact change eq (extendChecks U (extendChecks b old))

def draw (old : Proof Δ (held k N q src.log u log w ctx xs cs))
    (ok : Proof Δ (eitherDraw k cfg src dst d g m r s a i f x)) :
    Proof Δ (held k N q dst.log u log w ctx xs cs) :=
  casesOf ok (drawn (PRA.under _ old) (.logical (.premise .zero)))
    (paired (PRA.under _ old) (.logical (.premise .zero)))

def oneMove (old : Proof Δ (held k N q src.log u log w ctx xs cs))
    (ok : Proof Δ (History.transition k cfg src dst x)) :
    Proof Δ (held k N q dst.log u log w ctx xs cs) :=
  casesOf ok (draw (PRA.under _ old) (.logical (.premise .zero)))
    (other (PRA.under _ old) (.logical (.premise .zero)))



def next (old : Proof Δ (held k N q (Saved.Pages.pages k policy g i) u log w ctx xs cs))
    (ok : Proof Δ (Inputs.passes (checkCode k policy) (.unary .succ i) g)) :
    Proof Δ (held k N q (Saved.Pages.pages k policy g (.unary .succ i)) u log w ctx xs cs) :=
  oneMove (src := Generate.decode (Generate.word k policy g i)) (dst := Generate.decode (Generate.word k policy g (.unary .succ i)))
    old (generatedStep ((Generate.nextEq _ _ _ _).eqTrans (Generate.updateEq _ _ _ _)) (readGuard (Inputs.lastTest ok)))

end Waiting
end Direct
end Higher
end RoofStep
end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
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
