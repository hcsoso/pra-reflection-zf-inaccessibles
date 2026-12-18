import TimeTravelZF.BoundaryTableNestedPlay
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
variable {dst : Row n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

/-- An ordinary ticket adds at most two pages. The controller can read
both log lengths without unpacking the selected command. -/
def extend (labels p q : Term n) :=
  Term.ternary .ifZero (.binary .sub (size q) (size p)) labels
    (.ternary .ifZero (.binary .sub (size q) (.unary .succ (size p)))
      (padLabels labels 1) (padLabels labels 2))

def fixed (labels : Term n) (eq : Proof Δ (.eq (size q) (size p))) :
    Proof Δ (.eq (extend labels p q) labels) :=
  selectZero _ _ ((mapTwo .sub eq (.refl _)).eqTrans (diffSelf _))

def single (labels : Term n) (eq : Proof Δ (.eq (size q) (.unary .succ (size p)))) :
    Proof Δ (.eq (extend labels p q) (padLabels labels 1)) := by
  have le := fitOfGap ((addZero _).eqTrans eq.symmEq)
  exact (selectLive _ _ (diffLive le)).eqTrans
    (selectZero _ _ ((mapTwo .sub eq (.refl _)).eqTrans (diffSelf _)))

def double (labels : Term n) (eq : Proof Δ (.eq (size q) (.unary .succ (.unary .succ (size p))))) :
    Proof Δ (.eq (extend labels p q) (padLabels labels 2)) := by
  have le := fitOfGap ((addZero _).eqTrans eq.symmEq)
  exact (selectLive _ _ (diffLive (withinPrev le))).eqTrans (selectLive _ _ (diffLive le))

def aligned (k : Nat) (N labels log : Term n) (row : Row n) :=
  Formula.conj (.eq (size labels) (size row.log))
    (Safe.valid k N row.log row.board labels log)

def padded (d : Nat) (sync : Proof Δ (.eq (size labels) (size p))) :
    Proof Δ (.eq (size (padLabels labels d)) (Ordinary.bump d (size p))) := by
  induction d with
  | zero => exact sync
  | succ d ih => exact (Travel.Birth.length _ _).eqTrans (mapOne .succ ih)

def keep (d : Nat) (sync : Proof Δ (.eq (size labels) (size src.log)))
    (old : Proof Δ (Safe.valid k N dst.log dst.board labels log))
    (length : Proof Δ (.eq (size dst.log) (Ordinary.bump d (size src.log))))
    (eq : Proof Δ (.eq (extend labels src.log dst.log) (padLabels labels d))) :
    Proof Δ (aligned k N (extend labels src.log dst.log) log dst) := by
  have prior := SetLog.advance (t := snapshot k dst.log dst.board) (fun h => h)
    (fun h => padKeep d h) (Proof.conjRight old)
  have count := (mapOne Lists.size eq).eqTrans ((padded d sync).eqTrans length.symmEq)
  exact .conjIntro count (.conjIntro (.conjLeft old) (.conjIntro (.conjLeft prior)
    ((mapTwo (Inputs.check (Entries.step (SetLog.filter Support.Check.Origin.inspect))) (.refl _)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) eq))).eqTrans (.conjRight prior))))

def draw (old : Proof Δ (aligned k N labels log src))
    (ok : Proof Δ (drawing k cfg src dst d g m r s a i f x)) :
    Proof Δ (aligned k N (extend labels src.log dst.log) log dst) := by
  have eq := (mapOne Lists.size (Proof.conjLeft (Proof.conjRight (Proof.conjRight ok)))).eqTrans
    (Target.appendSize src.log (chargedBody d g m r s))
  exact keep 1 (.conjLeft old) (Safe.draw (.conjRight old) ok) eq (single _ eq)

def batch (old : Proof Δ (aligned k N labels log src))
    (ok : Proof Δ (pairing k cfg src dst d g m r s a)) :
    Proof Δ (aligned k N (extend labels src.log dst.log) log dst) := by
  let b := chargedBody d g m r s
  have e := Target.appendSize (Δ := Δ) src.log b
  have h := (Target.appendSize (Series.logAt k cfg.budget src.log b a 1)
    (Series.body k cfg.budget src.log b a 1)).eqTrans (mapOne .succ e)
  have eq := (mapOne Lists.size (Proof.conjLeft (Proof.conjRight (Proof.conjRight ok)))).eqTrans h
  exact keep 2 (.conjLeft old) (Safe.batch (.conjRight old) ok) eq (double _ eq)

def anyDraw (old : Proof Δ (aligned k N labels log src))
    (ok : Proof Δ (eitherDraw k cfg src dst d g m r s a i f x)) :
    Proof Δ (aligned k N (extend labels src.log dst.log) log dst) :=
  casesOf ok (draw (PRA.under _ old) (.logical (.premise .zero)))
    (batch (PRA.under _ old) (.logical (.premise .zero)))

def back (old : Proof Δ (aligned k N labels log src))
    (ok : Proof Δ (returning k cfg src dst x y s r a d v g w)) :
    Proof Δ (aligned k N (extend labels src.log dst.log) log dst) := by
  have h1 := Proof.conjRight ok
  have h2 := Proof.conjRight h1
  have h3 := Proof.conjRight h2
  have h4 := Proof.conjRight h3
  have h5 := Proof.conjRight h4
  have h6 := Proof.conjRight h5
  have h7 := Proof.conjRight h6
  have h8 := Proof.conjRight h7
  have h9 := Proof.conjRight h8
  have h10 := Proof.conjRight h9
  have h11 := Proof.conjRight h10
  have eq := mapOne Lists.size (Proof.conjLeft (Proof.conjRight h11))
  exact keep 0 (.conjLeft old) (Safe.back (.conjRight old) ok) eq (fixed _ eq)

def reset (old : Proof Δ (aligned k N labels log src))
    (ok : Proof Δ (descending k cfg src dst d g m s x)) :
    Proof Δ (aligned k N (extend labels src.log dst.log) log dst) :=
  by
  have eq := mapOne Lists.size (Proof.conjLeft (Proof.conjRight (Proof.conjRight ok)))
  exact keep 0 (.conjLeft old) (Safe.reset (.conjRight old) ok) eq (fixed _ eq)

def other (old : Proof Δ (aligned k N labels log src))
    (ok : Proof Δ (.imp (descending k cfg src dst d g m c j).neg
      (returning k cfg src dst x y s r a A v B w))) :
    Proof Δ (aligned k N (extend labels src.log dst.log) log dst) :=
  casesOf ok (reset (PRA.under _ old) (.logical (.premise .zero)))
    (back (PRA.under _ old) (.logical (.premise .zero)))

def transition (old : Proof Δ (aligned k N labels log src))
    (ok : Proof Δ (History.transition k cfg src dst t)) :
    Proof Δ (aligned k N (extend labels src.log dst.log) log dst) :=
  casesOf ok (anyDraw (PRA.under _ old) (.logical (.premise .zero)))
    (other (PRA.under _ old) (.logical (.premise .zero)))


end Labels

end Controller

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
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
