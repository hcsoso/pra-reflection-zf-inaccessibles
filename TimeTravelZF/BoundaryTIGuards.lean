import TimeTravelZF.BoundaryTIReturn
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan Lowering
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {N p s log f g c u a b : Term n} {A B : Signed.Formula}
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open Cert (header)
open Track.Batch (baseAt testAt)
variable {z : Term n} {i : Nat}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
variable {k : Nat} {tab board bound labels : Term n}

def guarded (labels s c : Term n) :=
  Formula.conj (Ledger.Physical.ok s c) (TreeCheck.ok labels s c)

def safeLeaf {j : Nat} (lo : 5 < j) (hi : j < 9) :
    Proof Δ (guarded labels s (node (header (tagTerm j f) x w z) .zero .zero)) :=
  .conjIntro (Ledger.Physical.leaf hi (Ledger.Physical.other (by omega) (by omega) (by omega)))
    (TreeCheck.leaf hi (TreeCheck.other (by omega) (by omega) (by omega) (by omega) (by omega)))

def safePair (l : Proof Δ (guarded labels s a)) (r : Proof Δ (guarded labels s b)) :
    Proof Δ (guarded labels s (node (header (joinCode 9 f g) x w z) a b)) :=
  .conjIntro (Ledger.Physical.combine (.conjLeft l) (.conjLeft r))
    (TreeCheck.combine (.conjRight l) (.conjRight r))

def safeNumber (l : Proof Δ (guarded labels s a)) :
    Proof Δ (guarded labels s (node (header (tagTerm 11 f) x w z) a .zero)) :=
  .conjIntro (Ledger.Physical.number (.conjLeft l)) (TreeCheck.number (.conjRight l))

def guards (dir : Directory n) (labels s w : Term n) (σ : Nat → Num) (z : Term n)
    (i : Nat) (A : Signed.Formula) :
    Proof Δ (guarded labels s (emit dir w σ z i A).tree) := by
  match A with
  | .atom (.eq a b) => exact safeLeaf (j := 6) (by decide) (by decide)
  | .atom (.lt a b) => exact safeLeaf (j := 7) (by decide) (by decide)
  | .neg B => exact safeLeaf (j := 8) (by decide) (by decide)
  | .conj B C =>
    exact safePair (guards dir labels s w σ (fst z) (i+2) B)
      (guards dir labels s w σ (snd z) (i+2+(Answers.table B).length) C)
  | .ex B =>
    exact safeNumber (guards dir labels s (Env.extended true w (fst z)) (Aux.under σ) (snd z) (i+2) B)
termination_by structural A

end TimeTravelZF.Inaccessible.Induction.NumericBridge
