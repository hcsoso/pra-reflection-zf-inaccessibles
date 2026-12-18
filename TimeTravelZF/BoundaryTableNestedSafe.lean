import TimeTravelZF.BoundaryTableNestedClassify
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

namespace Transfer

namespace Dest
open Cert.Vault.Special.Mixed (item guarded selectLive selectZero extract)
variable {gate : Program 1}
open Depth.Ledger
open Support.Check (which)
open Support.Check.Scope (bodyOf argsOf selection)
variable {labels : Term n}

namespace Safe

def valid (k : Nat) (N p b labels log : Term n) :=
  Formula.conj (sites Seal.Back.replayGate log) (SetLog.valid N (snapshot k p b) labels log)

def nil (k : Nat) (N p b labels : Term n) :
    Proof Δ (valid k N p b labels .zero) :=
  .conjIntro (empty _) (SetLog.initial _ _ _)

def relocate (B : Term n) (eq : Proof Δ (.eq q p))
    (old : Proof Δ (valid k N p b labels log)) :
    Proof Δ (valid k N q B labels log) := by
  have pages : Proof Δ (.eq (fst (snapshot k q B)) (fst (snapshot k p b))) :=
    (pairFields.left _ _).eqTrans ((mapTwo (Lists.transform (pageReader k)) eq (.refl .zero)).eqTrans
      (pairFields.left _ _).symmEq)
  exact .conjIntro (.conjLeft old) (.conjIntro
    ((mapTwo (Inputs.check (Entries.step (SetLog.filter Support.Check.inspect))) (.refl _)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) pages))).eqTrans
        (.conjLeft (.conjRight old))) (.conjRight (.conjRight old)))

def appendPage (B : Term n) (old : Proof Δ (valid k N p b labels log)) :
    Proof Δ (valid k N (savedPage p b) B labels log) :=
  .conjIntro (.conjLeft old) (SetLog.advance
    (fun hit => Preserve.oldPage B hit) (fun hit => hit) (.conjRight old))

def draw (old : Proof Δ (valid k N src.log src.board labels log))
    (ok : Proof Δ (drawing k cfg src dst d g m r s a i f x)) :
    Proof Δ (valid k N dst.log dst.board labels log) :=
  relocate _ (.conjLeft (.conjRight (.conjRight ok)))
    (appendPage dst.board (relocate (chargedBody d g m r s) (.refl _) old))

def batch (old : Proof Δ (valid k N src.log src.board labels log))
    (ok : Proof Δ (pairing k cfg src dst d g m r s a)) :
    Proof Δ (valid k N dst.log dst.board labels log) := by
  let b := chargedBody d g m r s
  have first := appendPage (Series.body k cfg.budget src.log b a 1) (relocate b (.refl _) old)
  exact relocate _ (.conjLeft (.conjRight (.conjRight ok))) (appendPage dst.board first)

def anyDraw (old : Proof Δ (valid k N src.log src.board labels log))
    (ok : Proof Δ (eitherDraw k cfg src dst d g m r s a i f x)) :
    Proof Δ (valid k N dst.log dst.board labels log) :=
  casesOf ok (draw (PRA.under _ old) (.logical (.premise .zero)))
    (batch (PRA.under _ old) (.logical (.premise .zero)))

def back (old : Proof Δ (valid k N src.log src.board labels log))
    (ok : Proof Δ (returning k cfg src dst x y s r a d v g w)) :
    Proof Δ (valid k N dst.log dst.board labels log) := by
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
  exact relocate _ (.conjLeft (.conjRight h11)) old

def reset (old : Proof Δ (valid k N src.log src.board labels log))
    (ok : Proof Δ (descending k cfg src dst d g m s x)) :
    Proof Δ (valid k N dst.log dst.board labels log) :=
  relocate _ (.conjLeft (.conjRight (.conjRight ok))) old

def other (old : Proof Δ (valid k N src.log src.board labels log))
    (ok : Proof Δ (.imp (descending k cfg src dst d g m c j).neg
      (returning k cfg src dst x y s r a A v B w))) :
    Proof Δ (valid k N dst.log dst.board labels log) :=
  casesOf ok (reset (PRA.under _ old) (.logical (.premise .zero)))
    (back (PRA.under _ old) (.logical (.premise .zero)))

def transition (old : Proof Δ (valid k N src.log src.board labels log))
    (ok : Proof Δ (History.transition k cfg src dst t)) :
    Proof Δ (valid k N dst.log dst.board labels log) :=
  casesOf ok (anyDraw (PRA.under _ old) (.logical (.premise .zero)))
    (other (PRA.under _ old) (.logical (.premise .zero)))

def reached (k : Nat) (policy : Program 3) (g i labels log : Term n) :=
  let row := Generate.decode (Generate.word k policy g i)
  valid k (header g).budget row.log row.board labels log

def advance (old : Proof Δ (reached k policy g i labels log))
    (steps : Proof Δ (Inputs.passes (checkCode k policy) (.unary .succ i) g)) :
    Proof Δ (reached k policy g (.unary .succ i) labels log) :=
  transition old (generatedStep ((Generate.nextEq _ _ _ _).eqTrans (Generate.updateEq _ _ _ _))
    (readGuard (Inputs.lastTest steps)))

end Safe

end Dest

end Transfer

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
