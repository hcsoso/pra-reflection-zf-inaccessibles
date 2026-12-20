import TimeTravelZF.CertificateVariableRestore

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open Template (HistoryRow Row)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports) {A : Formula 29}


open Restart.Cutoff.Guarded (join)
open Inaccessible.Induction.Transfer.Funded (Model)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (twin carriedAt cargo cargoReply carryCycle extendShelf filesAt filtered)


open Restart.Cutoff.Guarded
open Restart.Cutoff.Guarded.Entries.Variable (block checked)
open Aux.Replay.Numeric.Internal.TreeScan.Travel (pair)

def packedInput (aux : Term 29) :=
  let s := Full.decodeAll (Term.var (n := 29))
  pair (.var 20) (Frozen.contents s.current (.var 17) (.var 10) aux)

def packedRows (aux : Term 29) :=
  let d := frameWidth k
  let Q := z.bind k P
  let f := Q.priceChannel k d
  let s := Q.scanner k d
  let a := packedInput aux
  Formula.conj (.conj (block f s a (.var 10)) (oldSites (Q.siteChannel k d) (.var 10)))
    (Restart.Cutoff.Guarded.Entries.Variable.checked f s a (.var 10))

def packProof (aux : Term 29) :
    Procedure (z.frame k P) (z.premises k P) (z.packedRows k P aux) := by
  let Q := z.bind k P
  let d := frameWidth k
  let src := (Full.decodeAll (Term.var (n := 29))).current
  have room := Q.returns k d (frameController k)
  have file : Procedure (z.frame k P) (z.premises k P) (z.sourceFormula k P) :=
    .logical (.premise .zero)
  have h := Entries.Variable.promote (p := .var 20) (g := .var 10)
    (fuel := Q.priceChannel k d) (scanner := Q.scanner k d)
    room.toSeedRoom room.mask src (.var 17) aux file.conjRight.conjLeft
  exact join room.wide (join room.wide h (.logical (.premise (.succ .zero))))
    (Entries.Variable.combined room.toSeedRoom h)

def packedHistory (aux : Term 29) : z.conclusionAt k P.guarded (z.packedRows k P.guarded aux) :=
  z.runFrame k P (z.packProof k P.guarded aux)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
