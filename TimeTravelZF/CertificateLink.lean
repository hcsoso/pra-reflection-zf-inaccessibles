import TimeTravelZF.CertificateProjection

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

open TreeScan.Travel (fst snd)
open Target (unaryEq binaryEq)

def frameBase := term (TreeScan.Env.nums (.var (n := 2) 1))
def frameP := Target.binary (program getDefault) (Target.c frameBase)
  (Target.numerals.apply₁ (.proj 0))
def linkFor (f g : Program 2) := TI.bin 2 (TI.bin 1 f (g.apply₂ (.proj 0) (.zero 2))) (.proj 1)
def linkStep := linkFor frameP read
def base := node 1 (node Base.Equations.literal Base.Equations.literal)
def linkP := Target.iterate base linkStep
def links (i : Nat) := linkP.eval (Fin.cases i Fin.elim0)

theorem frameEq (i b j : Nat) :
    frameP.eval (two i b) = term (TreeScan.Library.Eval.frame (.var (n := j+3) 1) i) := by
  rw [frameP,binaryEq,cEq,app₁,project,first₂]
  change TI.binaryApp _ _ (Target.N i) = _
  rw [Target.numeralEq i (j+3)]
  rfl

theorem grow (f g : Program 2) (i : Nat) :
    let L := fun j => (Target.iterate base (linkFor f g)).eval (Fin.cases j Fin.elim0)
    L (i+1) = TI.andCode (node 1 (node (f.eval (two i (L i))) (g.eval (two i 0)))) (L i) := by
  dsimp only
  rw [Target.iterSucc]
  conv => lhs; arg 1; unfold linkFor
  simp only [TI.bin,TI.joinEval,TI.cEval,app₂,project,first₂,last₂,Symbol.zeroEval,TI.andCode]

theorem linkNext (i j : Nat) :
    links (i+1) = TI.andCode (node 1 (node
      (term (TreeScan.Library.Eval.frame (.var (n := j+3) 1) i))
      (term (fst (projectAt (.var (n := j+3) 0) i))))) (links i) := by
  have rd : read.eval (two i 0) = term (fst (projectAt (.var (n := j+3) 0) i)) :=
    readEq (0 : Fin (j+3)) i
  have h := grow frameP read i
  dsimp only at h
  rw [frameEq _ _ j,rd] at h
  exact h

theorem linkAt (j r i : Nat) (h : i ≤ r) :
    links i = formula (Provenance.slots (.var 1) (Answers.vector r (.var (n := j+3) 0)) i) := by
  induction i with
  | zero => exact Target.iterZero _ _
  | succ i ih =>
    rw [linkNext i j,Provenance.slots,getVector _ h,ih (Nat.le_of_succ_le h)]
    rfl

def checks := linkP.apply₁ Uniform.arityP
theorem checksEval (A : Signed.Formula) (j : Nat) :
    checks.eval (Fin.cases A.code Fin.elim0) = formula (link A j) := by
  rw [checks,app₁]
  change links (Uniform.arity A.code) = _
  rw [Uniform.arityCode]
  exact linkAt j _ _ (Nat.le_refl _)

end TimeTravelZF.Arithmetic.Certificate.ClaimCode