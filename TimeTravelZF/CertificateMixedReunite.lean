import TimeTravelZF.CertificateMixedCaller
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan
open TreeScan.Travel.Agreement.ProofTree.Depth
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
open Inaccessible.Induction
open NumericBridge.Tower (Site)
variable {n : Nat} {Δ : List (Formula n)} {G : Site n} {u f x c z a b t : Term n}
set_option maxHeartbeats 250000


open Template (Row)
open Path.ArithmeticRead (direct directValid)
open Path (unary fromEnv)
open SourceProgram (value valueOk)
variable {w g : Term n}

namespace Descent
variable {k : Nat} {r : Fin 6 → Term n}


open NumericBridge.Tower.Runtime (extendsLog transferDestination identity realize)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply (validOutput)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Physical (fields body bodyAt fixed)
open ReplyAssembly (grow)
variable {l h p q : Term n}
namespace Redirect

/-- The saved address and the newly built tree are different components.
Only the log is shared, after transport along growth. -/
def reunite {labels tape : Term n}
    (old : Proof Δ (NumericBridge.Tower.destination (G.update l) z a x c))
    (more : Proof Δ (extendsLog l h))
    (fresh : Proof Δ (validOutput G labels tape h z a ⟨p,q⟩)) :
    Proof Δ (Provenance.moving G.level G.budget G.table G.pages G.board h z a x c p q) :=
  .conjIntro (transferDestination (G := G) more old)
    (realize fresh.conjLeft.conjLeft (identity h))

def station (k : Nat) : Site 14 := ⟨k,.var 0,.var 1,.var 2,.var 3,.var 6,.zero⟩
def savedAt (k : Nat) := NumericBridge.Tower.destination ((station k).update (.var 11))
  (.var 7) (.var 8) (.var 12) (.var 13)
def growth : Formula 14 := extendsLog (.var 11) (.var 6)
def freshArgs := fields (fixed 14 (by decide)) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)
def freshAt (k : Nat) := (TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Physical.body k).subst freshArgs
def combined (k : Nat) : Formula 14 := Provenance.moving k (.var 0) (.var 1) (.var 2)
  (.var 3) (.var 6) (.var 7) (.var 8) (.var 12) (.var 13) (.var 9) (.var 10)

def mergeLaw (k : Nat) : Proof [] (.imp (savedAt k) (.imp growth (.imp (freshAt k) (combined k)))) := by
  unfold freshAt
  rw [bodyAt]
  exact .impIntro (.impIntro (.impIntro (reunite (G := station k) (l := .var 11) (h := .var 6)
    (z := .var 7) (a := .var 8) (x := .var 12) (c := .var 13) (p := .var 9) (q := .var 10)
    (labels := .var 4) (tape := .var 5)
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))))

def oldWorld (r : Fin 6 → Term n) (l : Term n) : Fin 6 → Term n :=
  Fin.cases (r 0) (Fin.cases (r 1) (Fin.cases (r 2) (Fin.cases (r 3)
    (Fin.cases l (fun _ => unary Lists.size l)))))

def merged (r : Fin 6 → Term n) (l h z a x c p q : Term n) :=
  ReplyAssembly.base r (j := 8)
    (Fin.cases h (Fin.cases z (Fin.cases (value a) (Fin.cases p
      (Fin.cases q (Fin.cases l (Fin.cases x (Fin.cases c Fin.elim0))))))))

theorem imageEq (r : Fin 6 → Term n) (l h z a x c p q : Term n) :
    ReplyAssembly.image (direct (merged r l h z a x c p q)) freshArgs =
      fields r h z (value a) p q :=
  ReplyAssembly.eleven rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem growEq (r : Fin 6 → Term n) (l h z a x c p q : Term n) :
    Pattern.form (direct (merged r l h z a x c p q)) growth = ReplyAssembly.grow l h := by rfl


def endpoint (k : Nat) (r : Fin 6 → Term n) (z a x c : Term n) :=
  Pattern.form (direct (args r x x x c z a a a)) (output k)

theorem reduceDestination {m : Nat} (σ : Pattern.Slots n m) (M : Site m) (Z A X C : Term m) :
    Pattern.form σ (NumericBridge.Tower.destination M Z A X C) =
      endpoint M.level (fun i => Pattern.expr (σ 0) (world M i))
        (Pattern.expr (σ 0) Z) (Pattern.expr (σ 0) A) (Pattern.expr (σ 0) X)
        (Pattern.expr (σ 0) C) := by rfl

theorem sizeWorld (k : Nat) (r : Fin 6 → Term n) (l h z a x c p q : Term n) :
    (fun i => Pattern.expr (direct (merged r l h z a x c p q) 0)
      (world ((station k).update (.var 11)) i)) = oldWorld r l := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))))) i

theorem savedEq (k : Nat) (r : Fin 6 → Term n) (l h z a x c p q u f : Term n) :
    Pattern.form (direct (merged r l h z a x c p q)) (savedAt k) =
      delivered k (oldWorld r l) u f x c z a := by
  unfold savedAt delivered slotsFor output
  rw [reduceDestination,reduceDestination,sizeWorld,sameWorld]
  rfl

end Redirect
end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive