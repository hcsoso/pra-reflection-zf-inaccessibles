import TimeTravelZF.BoundaryTIProvenanceReentry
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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded (field stamp logged fieldEq entryAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall (reference sourceEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (fieldsAt)
open Answers
variable {test : Program 1}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open ProofTree.Depth NumericBridge
variable {G : Tower.Site n} {u f c : Term n}
open Track.Batch (noteAt refAt)
open Inputs
variable {R : Formula n}

def request (G : Tower.Site n) (x c w : Term n) (xs : List (Term n)) (B : Signed.Formula) :=
  Formula.conj (Tower.destination G w (quoted Signed.Term.var B) x c)
    (.conj (slots w xs B.arity) (Witness.available xs B))

def ignoreBatch (h : Proof Δ (NumericBridge.packet T g xs i A)) :
    Proof Δ (Witness.available xs A) := by
  refine .exElim h ?_
  rw [Witness.lifted]
  exact Witness.pack (x := snd (.var 0)) (.conjRight (.conjLeft (.logical (.premise .zero))))

def Leaves (Δ : List (Formula n)) (T : Signed.Formula) (G : Tower.Site n) (R : Formula n) :=
  ∀ (j : Nat) (B : Signed.Formula) (a b v : Term n) (ys : List (Term n)),
    Occurs T j B → B.arity ≤ ys.length → Proof (request G a b v ys B :: Δ) R

def Priced (Δ : List (Formula n)) (T : Signed.Formula) (G : Tower.Site n) (d : Nat)
    (R : Formula n) :=
  ∀ (j : Nat) (B : Signed.Formula) (a b v : Term n) (ys : List (Term n)),
    Occurs T j B → B.arity ≤ ys.length → Tower.grade B + 1 ≤ d →
      Proof (request G a b v ys B :: Δ) R

def pricedOffer {u f x c w : Term n} {xs : List (Term n)} {i : Nat}
    (A : Signed.Formula) (pos : Occurs T i A) (scope : A.arity ≤ xs.length)
    (limit : Tower.grade A ≤ d) (run : Priced Δ T G d R) :
    Proof Δ (.imp (slots w xs A.arity)
      (.imp (Tower.offer T G .zero u f x c w Signed.Term.var xs i A) R)) := by
  match A with
  | .atom _ => exact .impIntro (.impIntro (.absurd (.logical (.premise .zero))))
  | .neg B =>
    refine .impIntro (.impIntro (.impElim
      (PRA.under _ (PRA.under _ (.impIntro (run _ B x c w xs pos.neg scope limit)))) ?_))
    have h : Proof (Tower.offer T G .zero u f x c w Signed.Term.var xs i (.neg B) ::
        slots w xs (Signed.Formula.neg B).arity :: Δ)
        (Tower.offer T G .zero u f x c w Signed.Term.var xs i (.neg B)) :=
      .logical (.premise .zero)
    have r := Proof.conjLeft h
    exact .conjIntro (Tower.changeTarget (.conjLeft r) (.conjLeft (.conjRight r))
      (.conjRight (.conjRight r))) (.conjIntro (.logical (.premise (.succ .zero)))
        (ignoreBatch (i := i+2) (T := T) (g := .zero) (.conjRight h)))
  | .conj B C =>
    simp only [Signed.Formula.arity,Nat.max_le] at scope
    have h := decode (Δ := slots w xs (Signed.Formula.conj B C).arity :: Δ)
      (w := w) (xs := xs) (d := max B.arity C.arity) (.logical (.premise .zero))
    refine .impIntro (branch ?_ ?_)
    · exact .impElim (PRA.under _ (pricedOffer B pos.left scope.1
          (Nat.le_trans (Nat.le_max_left _ _) limit) run))
        (encode (h.restrict (Nat.le_max_left _ _)))
    · exact .impElim (PRA.under _ (pricedOffer C pos.right scope.2
          (Nat.le_trans (Nat.le_max_right _ _) limit) run))
        (encode (h.restrict (Nat.le_max_right _ _)))
  | .ex B =>
    have le : B.arity ≤ (Signed.Formula.ex B).arity+1 := by
      simp only [Signed.Formula.arity]; omega
    have h := decode (Δ := slots w xs (Signed.Formula.ex B).arity :: Δ)
      (w := w) (xs := xs) (d := (Signed.Formula.ex B).arity) (.logical (.premise .zero))
    have hv := (h.extend (lhs x)).restrict le
    rw [Transfer.Matrix.underVar] at hv
    rw [Tower.offer,Transfer.Matrix.underVar]
    exact .impIntro (.impElim (PRA.under _ (pricedOffer B pos.ex
      (xs := lhs x :: xs) (by simp only [List.length_cons]; omega) limit run)) (encode hv))
termination_by structural A

def reduceOffer {u f x c w : Term n} {xs : List (Term n)} {i : Nat}
    (A : Signed.Formula) (pos : Occurs T i A) (scope : A.arity ≤ xs.length)
    (run : Leaves Δ T G R) :
    Proof Δ (.imp (slots w xs A.arity)
      (.imp (Tower.offer T G .zero u f x c w Signed.Term.var xs i A) R)) :=
  pricedOffer A pos scope (Nat.le_refl _) (fun j B a b v ys q e _ => run j B a b v ys q e)

end TimeTravelZF.Inaccessible.Induction.Provenance
