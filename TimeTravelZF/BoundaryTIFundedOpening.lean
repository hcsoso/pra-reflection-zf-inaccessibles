import TimeTravelZF.BoundaryTIFundedCut
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Funded
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
open Deduction.Permanent
open Deduction.Permanent.Merge.Reserve.History
open Generate Generate.Command Generate.Command.Launch
open Travel.Funding (depth demand required)
open NumericBridge (Tower.grade)
variable {n k m : Nat} {Δ : List (Formula n)} {A : Signed.Formula}
open HistoryInduction (nonempty)
open Annotated (put family)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)

theorem tapeSubst (σ : Fin n → Term m) (k : Nat) :
    (BankSeed.tape k).subst σ = BankSeed.tape k := by
  simp only [BankSeed.tape,BankSeed.births,Deduction.Permanent.insert,addMove,
    Deduction.Action.tag,Deduction.Source.cell,roof,batch,Term.subst_binary,
    Term.subst_zero,Term.subst_one,numberSubst]

def atStart (k : Nat) (h : Term n) := Formula.eq h (BankSeed.tape k)

def annotate (k : Nat) (P : Formula (n+2)) :=
  Formula.imp (atStart k (.var 1)).neg P

theorem expand (σ : Fin n → Term m) (k : Nat) (P : Formula (n+2)) (z h : Term m) :
    (annotate k P).subst (put z (put h σ)) =
      .imp (atStart k h).neg (P.subst (put z (put h σ))) := by
  simp only [annotate,atStart,Formula.neg,Formula.subst,tapeSubst]
  rfl

def opening (k : Nat) (b : Term n) (P : Formula (n+2)) :
    HistoryInduction.Proof (language k) Δ
      (nonempty (language k) (family b (annotate k P))) := by
  refine Annotated.beginAt (h := BankSeed.tape k) (z := .zero) (.arithmetic ?_)
  rw [Annotated.valid,Term.subst_var,expand]
  exact .conjIntro (Deduction.Permanent.legal (BankSeed.result k b))
    (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (.refl _))))

def ongoing {P : Formula (n+2)} {σ : Fin n → Term m} {z h : Term m}
    {Γ : List (Formula m)} (ok : HistoryInduction.Proof (language k) Γ (P.subst (put z (put h σ)))) :
    HistoryInduction.Proof (language k) Γ ((annotate k P).subst (put z (put h σ))) := by
  rw [expand]
  exact .impIntro (ok.under _)

end TimeTravelZF.Inaccessible.Induction.Transfer.Funded
