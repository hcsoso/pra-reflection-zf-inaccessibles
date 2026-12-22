import TimeTravelZF.CertificateSessionMinimumRootVector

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
open Loaded.ArithmeticSeed (baseAt)

def atPolicy (k : Nat) (pol : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m) :=
  let a := Funded.term k T ok
  let M := Funded.model T ok
  let g := M.input k a
  vector k pol g a (compiledTable (M.program k) a)
    (Mixed.now k pol g .zero).tape (M.tree k a) (baseAt k T ok)

theorem policyMatch {z : Fields} {k : Nat} {T : Signed.Formula} {ok : T.arity ≤ m}
    (h : Genuine z k T ok) :
    Pattern.Matches (two m T.code) (z.physicalSlots k) (atPolicy k (.zero 3) T ok) :=
  realMatch h

def tagsCongr {p q : Term n} (e : Proof Δ (.eq p q)) :
    Proof Δ (.eq (Labels.prepareTags p) (Labels.prepareTags q)) :=
  mapThree .ifZero (mapTwo .sub (mapOne Lists.size e) (.refl _))
    (mapThree .ifZero (mapTwo .sub (.refl _) (mapOne Lists.size e)) (.refl _) e) e

def vectorCongr (k : Nat) (pol pol' : Program 3) (g p c t t' x : Term n)
    (B : Loaded.ArithmeticSeed.Base n) (et : Proof Δ (.eq t t')) (i : Fin 29) :
    Proof Δ (.eq (vector k pol g p c t x B i) (vector k pol' g p c t' x B i)) := by
  have e := (Mixed.startEq (Δ := Δ) k pol g).eqTrans (Mixed.startEq k pol' g).symmEq
  have l := mapOne .leftCode e
  have r := mapOne .rightCode e
  have ll := mapOne .leftCode l
  have rl := mapOne .rightCode l
  have rrl := mapOne .rightCode rl
  have lr := mapOne .leftCode r
  have rlr := mapOne .rightCode lr
  have rr := mapOne .rightCode r
  have rrr := mapOne .rightCode rr
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (
    Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (
    Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (
    Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (
    Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (
    Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (
    Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (
    Fin.cases ?_ (fun j => Fin.elim0 j))))))))))))))))))))))))))))) i
  · exact mapOne .leftCode ll
  · exact mapOne .rightCode ll
  · exact mapOne .leftCode rl
  · exact mapOne .leftCode rrl
  · exact mapOne .rightCode rrl
  · exact mapOne .leftCode lr
  · exact mapOne .leftCode rlr
  · exact mapOne .rightCode rlr
  · exact mapOne .leftCode rr
  · exact mapOne .leftCode rrr
  all_goals first | exact Proof.refl _ | exact tagsCongr (mapOne .leftCode ll) | exact et

def realCongr (k : Nat) (pol pol' : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m)
    {Δ : List (Formula (m+1))} (i : Fin 29) :
    Proof Δ (.eq (real k pol T ok i) (real k pol' T ok i)) :=
  vectorCongr k pol pol' _ _ _ _ _ _ _ (.refl _) i

def policyCongr (k : Nat) (pol pol' : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m)
    {Δ : List (Formula (m+1))} (i : Fin 29) :
    Proof Δ (.eq (atPolicy k pol T ok i) (atPolicy k pol' T ok i)) :=
  vectorCongr k pol pol' _ _ _ _ _ _ _
    ((Template.Boot.policyIndependent k pol _).eqTrans
      (Template.Boot.policyIndependent k pol' _).symmEq) i

end SeedInput
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
