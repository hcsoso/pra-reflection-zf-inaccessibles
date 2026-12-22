import TimeTravelZF.CertificateSessionMinimumRootMatch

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

open Transfer
open TreeScan.Travel.Reindex (emptyFrame compiledTable)
open Loaded (Journal.blanks)
open Loaded.ArithmeticSeed (baseAt)
open TreeScan.Travel (fst snd)

def vector (k : Nat) (pol : Program 3) (g p costTab tape tree : Term n)
    (B : Loaded.ArithmeticSeed.Base n) (i : Fin 29) : Term n :=
  let r := Mixed.now k pol g .zero
  let c := History.header g
  [r.log,r.board,r.key,r.marker,r.amount,r.first,r.second,r.domain,r.graph,r.grade,
   B.log,.zero,tree,emptyFrame,B.ctx,B.xs,B.cs,Labels.initial k pol g,
   Journal.blanks,B.shelf,p,c.budget,c.archive,c.base,c.height,c.domain,c.graph,costTab,tape].getD i.val .zero

theorem lookupSub (ρ : Fin n → Term m) (v : List (Term n)) (i : Nat) :
    (v.getD i .zero).subst ρ = (v.map (Term.subst ρ)).getD i .zero := by
  induction v generalizing i with
  | nil => cases i <;> exact Term.subst_zero ρ
  | cons a v ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem labelsSub (ρ : Fin n → Term m) (k : Nat) (pol : Program 3) (g : Term n) :
    (Labels.initial k pol g).subst ρ = Labels.initial k pol (g.subst ρ) := by
  subst_history_rows Labels.initial

theorem blanksSub (ρ : Fin n → Term m) :
    Journal.blanks.subst ρ = Journal.blanks := by
  subst_history_rows Journal.blanks

theorem emptySub (ρ : Fin n → Term m) :
    emptyFrame.subst ρ = emptyFrame := by
  subst_history_rows TreeScan.Travel.Reindex.emptyFrame

def real (k : Nat) (pol : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m) :=
  let a := Funded.term k T ok
  let M := Funded.model T ok
  vector k pol (M.input k a) a (compiledTable (M.program k) a)
    (firstArgs k (.unary (M.fuel k) a) a) (M.tree k a) (baseAt k T ok)

set_option pp.maxSteps 120
theorem chargedSub (ρ : Fin n → Term m) (g : Term n) :
    (History.header g).base.subst ρ = (History.header (g.subst ρ)).base := by
  subst_history_rows History.header

theorem sourceEq (k : Nat) (T : Signed.Formula) (ok : T.arity ≤ m) :
    source k T ok = real k (.zero 3) T ok := by
  funext i
  unfold source layout real vector
  rw [lookupSub]
  simp only [List.map_cons,List.map_nil,labelsSub,blanksSub,emptySub,
    Mixed.now,History.Generate.decode,Mixed.reg,fst,snd,chargedSub,
    Term.subst_unary,Term.subst_binary,Term.subst_zero,Restart.Cutoff.rootSub]
  simp only [History.header, fst, snd, Term.subst_unary,
    Restart.Cutoff.rootSub]
  rfl

theorem realMatch {z : Fields} {k : Nat} {T : Signed.Formula} {ok : T.arity ≤ m}
    (h : Genuine z k T ok) :
    Pattern.Matches (two m T.code) (z.physicalSlots k) (real k (.zero 3) T ok) := by
  rw [← sourceEq]
  exact physicalMatch h

end SeedInput
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
