import TimeTravelZF.BoundaryTISeedReady
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Travel TreeScan.Travel.Agreement
open ProofTree.Depth Inputs Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open NumericBridge (Matches quoted)
open NumericBridge renaming Position → Occurs
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
variable {n m : Nat} {Δ : List (Formula n)} {w z x y t g : Term n}
variable {xs : List (Term n)} {i j d : Nat} {A T : Signed.Formula}
open Stored
variable {P : Formula 1} {q : Program 2}

def append (row : Proof Δ (check P x)) (old : Proof Δ (valid P g)) :
    Proof Δ (valid P (Travel.snoc g x)) := by
  let E := mem (Travel.snoc (rise g) (rise x)) (.var 0)
  have transfer : Proof Δ (.imp (check P x) (.imp (valid P g) (valid P (Travel.snoc g x)))) := by
    refine .impIntro (.impIntro ?_)
    unfold valid
    rw [show rise (Travel.snoc g x) = Travel.snoc (rise g) (rise x) by
      simp only [rise,Travel.snoc,TreeScan.push,Term.rename_binary,Term.rename_zero]]
    refine .allIntro (.impIntro ?_)
    let Ξ := E :: (valid P g :: check P x :: Δ).map Formula.weaken
    have a : Proof Ξ (check P x).weaken := .logical (.premise (.succ (.succ .zero)))
    have b : Proof Ξ (valid P g).weaken := .logical (.premise (.succ .zero))
    rw [wkCheck] at a
    rw [wkValid] at b
    have hit : Proof Ξ E := assumeEq
    exact Color.Picture.splitLast hit (get (PRA.under _ b) assumeEq) (move assumeEq (PRA.under _ a))
  exact .impElim (.impElim transfer row) old

def fromScan (scan : Proof Δ (Entries.allAt q g .zero))
    (use : ∀ {Γ : List (Formula (n+1))} {x : Term (n+1)},
      Proof Γ (.eq (.binary q x .zero) .one) → Proof Γ (check P x)) :
    Proof Δ (valid P g) := by
  have law : Proof Δ (.imp (Entries.allAt q g .zero) (valid P g)) := by
    refine .impIntro (.allIntro (.impIntro ?_))
    let Ξ := mem (rise g) (.var 0) :: Formula.weaken (Entries.allAt q g .zero) :: Δ.map Formula.weaken
    have a : Proof Ξ (Formula.weaken (Entries.allAt q g .zero)) := .logical (.premise (.succ .zero))
    simp only [Entries.allAt,Inputs.passes,Inputs.bad,Travel.size,Travel.pair,Formula.weaken,Formula.rename,
      Term.rename_binary,Term.rename_zero,Term.rename_unary] at a
    exact use (Entries.get a (Reindex.search (g := rise g) (a := .var 0) assumeEq))
  exact .impElim law scan

end TimeTravelZF.Inaccessible.Induction.Provenance
