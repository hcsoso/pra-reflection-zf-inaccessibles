import TimeTravelZF.BoundarySupplyAnchor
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

namespace Pages
variable {dst : Row n} {idx page : Term n}


def restored (old : Proof Δ (Travel.slot src.log idx page))
    (ok : Proof Δ (returning k cfg src dst x y s r a d v g w)) :
    Proof Δ (Travel.slot dst.log idx page) := by
  have q := Proof.conjRight (.conjRight (.conjRight (.conjRight ok)))
  have h := Proof.conjRight (.conjRight (.conjRight (.conjRight q)))
  have row := Proof.conjRight (.conjRight (.conjRight (.conjRight h)))
  exact (mapTwo Lists.lookup (Proof.conjLeft row) (.refl _)).eqTrans old

def other (old : Proof Δ (Travel.slot src.log idx page))
    (ok : Proof Δ (.imp (descending k cfg src dst d g m c j).neg
      (returning k cfg src dst x y s r a A v B w))) :
    Proof Δ (Travel.slot dst.log idx page) := by
  refine casesOf ok ?_ (restored (PRA.under _ old) (.logical (.premise .zero)))
  have hit : Proof (descending k cfg src dst d g m c j :: Δ)
      (descending k cfg src dst d g m c j) := .logical (.premise .zero)
  have eq := Proof.conjLeft (Proof.conjRight (.conjRight hit))
  exact (mapTwo Lists.lookup eq (.refl _)).eqTrans (PRA.under _ old)

def drawn (old : Proof Δ (Travel.slot src.log idx page))
    (ok : Proof Δ (drawing k cfg src dst d g m r s a i f x)) :
    Proof Δ (Travel.slot dst.log idx page) :=
  (mapTwo Lists.lookup (Proof.conjLeft (.conjRight (.conjRight ok))) (.refl _)).eqTrans
    (Travel.Birth.old (cell (chargedBody d g m r s) .zero) old)

def paired (old : Proof Δ (Travel.slot src.log idx page))
    (ok : Proof Δ (pairing k cfg src dst d g m r s a)) :
    Proof Δ (Travel.slot dst.log idx page) := by
  let b := chargedBody d g m r s
  let u := Series.body k cfg.budget src.log b a 1
  have eq := Proof.conjLeft (Proof.conjRight (.conjRight ok))
  exact (mapTwo Lists.lookup eq (.refl _)).eqTrans
    (Travel.Birth.old (cell u .zero) (Travel.Birth.old (cell b .zero) old))

def draw (old : Proof Δ (Travel.slot src.log idx page))
    (ok : Proof Δ (eitherDraw k cfg src dst d g m r s a i f x)) :
    Proof Δ (Travel.slot dst.log idx page) :=
  casesOf ok (drawn (PRA.under _ old) (.logical (.premise .zero)))
    (paired (PRA.under _ old) (.logical (.premise .zero)))

def step (old : Proof Δ (Travel.slot src.log idx page))
    (ok : Proof Δ (History.transition k cfg src dst x)) :
    Proof Δ (Travel.slot dst.log idx page) :=
  casesOf ok (draw (PRA.under _ old) (.logical (.premise .zero)))
    (other (PRA.under _ old) (.logical (.premise .zero)))

def pages (k : Nat) (policy : Program 3) (g i : Term n) := (decode (Generate.word k policy g i)).log

def next (old : Proof Δ (Travel.slot (pages k policy g i) idx page))
    (ok : Proof Δ (Inputs.passes (checkCode k policy) (.unary .succ i) g)) :
    Proof Δ (Travel.slot (pages k policy g (.unary .succ i)) idx page) :=
  step (src := decode (Generate.word k policy g i)) (dst := decode (Generate.word k policy g (.unary .succ i)))
    old (generatedStep ((nextEq _ _ _ _).eqTrans (updateEq _ _ _ _)) (readGuard (Inputs.lastTest ok)))

end Pages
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
