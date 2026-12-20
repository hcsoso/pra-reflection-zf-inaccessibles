import TimeTravelZF.CertificateUniformRoot

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.GateCode
open Program Stopping PRLogic
open Inaccessible.Induction.Transfer
open Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming code → permitCode
open Pattern (eval consEval numeralEval)
open Scan (cons)
variable {n : Nat} {ρ : Fin n → Nat} {x y z : Term n} {a b c : Program 1}

/-- Build the syntax of a program application from codes for its arguments. -/
def app (r : Nat) (f args : Term n) :=
  cons (.numeral 3) (cons (.numeral r) (cons f args))

def threeArgs (f x y z : Term n) :=
  app 3 f (cons x (cons y (cons z (.numeral 0))))

theorem threeArgsEq {m : Nat} {a b c : Program m} {f : Program 3} {w : Term n}
    (hf : eval ρ w = program f) (hx : eval ρ x = program a)
    (hy : eval ρ y = program b) (hz : eval ρ z = program c) :
    eval ρ (threeArgs w x y z) = program (f.apply₃ a b c) := by
  simp only [threeArgs,app,consEval,numeralEval,hf,hx,hy,hz,apply₃,program,args]

def less (x y t e : Term n) :=
  threeArgs (.numeral (program Program.ifZero))
    (app 2 (.numeral (program Program.sub)) (cons y (cons x (.numeral 0)))) e t

theorem lessEq {m : Nat} {a b c d : Program m} {w : Term n}
    (hx : eval ρ x = program a) (hy : eval ρ y = program b)
    (hz : eval ρ z = program c) (hw : eval ρ w = program d) :
    eval ρ (less x y z w) = program (Program.ifLt a b c d) := by
  unfold less Program.ifLt
  apply threeArgsEq (numeralEval _ _) _ hw hz
  rw [apply₂,program,args,args,args]
  simp only [app,consEval,numeralEval,hx,hy]

def select (m : Nat) (x y z : Term n) :=
  less x (.numeral (program (constNat m 1))) z
    (less x (.numeral (program (constNat m 2))) y z)

theorem selectEq {m : Nat} {a b c : Program m}
    (hx : eval ρ x = program a) (hy : eval ρ y = program b)
    (hz : eval ρ z = program c) :
    eval ρ (select m x y z) = program (ifOne a b c) :=
  lessEq hx (numeralEval _ _) hz (lessEq hx (numeralEval _ _) hy hz)

def insert (x z : Term n) := select 1 x (.numeral (program (constNat 1 1))) z

theorem insertEq (hx : eval ρ x = program a) (hz : eval ρ z = program c) :
    eval ρ (insert x z) = program (ifOne a (constNat 1 1) c) :=
  selectEq hx (numeralEval _ _) hz

def checked (test : Term n) :=
  let L := fun x : Program 1 => Program.leftCode.apply₁ x
  let R := fun x : Program 1 => Program.rightCode.apply₁ x
  let row := R (.proj 0)
  let v := L (R (L (R row)))
  let amount := L (R (R v))
  let need := Program.succ.apply₁ (Aux.Replay.Numeric.gradeCode.apply₁ (L row))
  let total := Program.add.apply₂ need (Program.sub.apply₂ amount need)
  let f := Term.numeral (n := n) (program Program.ifZero)
  let nil := Term.numeral (n := n) (program (.zero 1))
  threeArgs f (.numeral (program (Program.sub.apply₂ total amount)))
    (threeArgs f (.numeral (program (Program.sub.apply₂ amount total))) test nil) nil

theorem checkedEq (hx : eval ρ x = program a) :
    eval ρ (checked x) = program (funded a) := by
  unfold checked funded
  dsimp only
  unfold Aux.Replay.Numeric.Internal.gate
  exact threeArgsEq (numeralEval _ _) (numeralEval _ _)
    (threeArgsEq (numeralEval _ _) (numeralEval _ _) hx (numeralEval _ _)) (numeralEval _ _)

def fallback := SetLog.choose Seal.Regular.Gate.code
def chain (l : List Aux.F) := Minimum.Gate.chain fallback l
def wrap (k : Nat) (x : Term n) :=
  insert (.numeral (program (funded (permitCode k)))) (checked x)

theorem wrapEq (k : Nat) (M : Funded.Model) (h : eval ρ x = program (chain M.catalogue)) :
    eval ρ (wrap k x) = program (legacyGate M k) :=
  insertEq (numeralEval _ _) (checkedEq h)

end TimeTravelZF.Arithmetic.Certificate.GateCode