import TimeTravelZF.CertificateSessionMinimumRootActual

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Launch.BankSeed.Numerals.Batch
open Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller
open Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 750000
namespace SeedInput


def prior (k : Nat) (g : Term n) : Loaded.ArithmeticSeed.Base n :=
  match k with
  | 0 => Loaded.ArithmeticSeed.blank
  | j+1 =>
    let im := Loaded.Journal.startImage j
    ⟨Loaded.read g im.log,Loaded.read g im.shelf,Loaded.read g im.ctx,
     Loaded.read g im.xs,Loaded.read g im.cs⟩

theorem priorAt (k : Nat) (M : Transfer.Funded.Model) (a : Term n) :
    prior k (M.input k a) = Loaded.ArithmeticSeed.initialBase M a k := by
  cases k <;> rfl

def extras (a : Term n) (B : Loaded.ArithmeticSeed.Base n) : Fin 6 → Term n :=
  Fin.cases (.unary (.proj 0) a) (Fin.cases B.log (Fin.cases B.ctx
    (Fin.cases B.xs (Fin.cases B.cs (Fin.cases B.shelf Fin.elim0)))))

def design (k : Nat) : Fin 6 → Term 4 :=
  let g := Launch.root k (.var (n := 4) 2) (.var 1)
  extras (.var 1) ((prior k g).append k g (.var 0))

def withFormula (z : Fields) (k : Nat) : Slots 2 4 :=
  prepend (fun d => direct (fun _ : Fin 4 => actualCode) d 0) (z.initialSlots k)

def withFormulaOk (z : Fields) (k : Nat) :
    Admissible hypotheses (withFormula z k) width :=
  prependOk (τ := z.initialSlots k) (ρ := direct (fun _ : Fin 4 => actualCode))
    (directValid (fun _ => safeOk _ _)) 0 (Template.Root.arguments k width z.symbol)

def values (k : Nat) (T : Signed.Formula) (ok : T.arity ≤ m) : Fin 4 → Term (m+1) :=
  Fin.cases (Transfer.Specialize.actual T (Reflection.variables m))
    (Layout.inputs k (Transfer.Funded.model T ok) (Transfer.Funded.term k T ok))

def Genuine (z : Fields) (k : Nat) (T : Signed.Formula) (ok : T.arity ≤ m) :=
  eval (two m T.code) z.symbol = program (Transfer.Specialize.rootProgram k T ok)

variable {z : Fields} {k : Nat} {T : Signed.Formula} {ok : T.arity ≤ m}

theorem firstMatch (h : Genuine z k T ok) :
    Pattern.Matches (two m T.code) (z.initialSlots k)
      (Layout.inputs k (Transfer.Funded.model T ok) (Transfer.Funded.term k T ok)) :=
  Layout.argumentsMatch (u := z.input) k m (Transfer.Funded.model T ok)
    (Transfer.Funded.term k T ok) (fun d => RootCode.rootEval (w := width) (x := z.symbol)
      (two m T.code) (Transfer.Specialize.rootProgram k T ok) d rfl h)

theorem withFormulaMatch (h : Genuine z k T ok) :
    Pattern.Matches (two m T.code) (withFormula z k) (values k T ok) := by
  intro d i
  refine Fin.cases ?_ (fun j => firstMatch h d j) i
  exact directEval _ (fun _ : Fin 4 => actualCode) 0 _ (actualEval T ok) d

end SeedInput

def rootSlots (z : Fields) (k : Nat) : Slots 2 6 :=
  Pattern.plug (SeedInput.withFormula z k) (SeedInput.design k)

def rootSlotsValid (z : Fields) (k : Nat) : Admissible hypotheses (z.rootSlots k) width :=
  (SeedInput.withFormulaOk z k).plug (SeedInput.design k)

def physicalSlots (z : Fields) (k : Nat) := z.launchSlots k (z.rootSlots k)

def physicalValid (z : Fields) (k : Nat) : Admissible hypotheses (z.physicalSlots k) width :=
  z.launchValid k (z.rootSlotsValid k)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
