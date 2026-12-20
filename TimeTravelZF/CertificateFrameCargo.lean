import TimeTravelZF.CertificateUseFrame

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

def premises :=
  let Q := z.bind k P
  let d := frameWidth k
  [z.sourceFormula k P, oldSites (Q.siteChannel k d) (.var 10),
    solvent (Q.ordinaryChannel k d) (.var 10), checks k, pages k, physical k, moving k, grade k, ready k]

def closeFrame (p : Procedure (z.frame k P) (z.premises k P) A) :
    Procedure (z.frame k P) [] (z.requirements k P A) :=
  .impIntro (.impIntro (.impIntro (.impIntro (.impIntro
    (.impIntro (.impIntro (.impIntro (.impIntro p))))))))

def runFrame (p : Procedure (z.frame k P.guarded) (z.premises k P.guarded) A) :
    z.conclusionAt k P.guarded A :=
  z.useGuarded k P (z.closeFrame k P.guarded p)

def carried (k : Nat) (f : Program 1) (s : Program 3) : Formula 29 :=
  .conj (physical k) (.conj (Symbolic.saved k f s) (pages k))

theorem carriedSpecialize (M : Model) (s : Program 3) (k : Nat) :
    let σ := Term.var (n := 29)
    let state := Full.decodeAll σ
    carried k (M.fuel k) s =
      carriedAt M s (σ 20) k (Full.contextAt σ) state.current (σ 27) (σ 17) (σ 18)
        state.log (σ 19) := rfl

def sourceRows :=
  let Q := z.bind k P
  let d := frameWidth k
  carried k (Q.priceChannel k d) (Q.scanner k d)

def carriedProof : Procedure (z.frame k P) (z.premises k P) (z.sourceRows k P) := by
  have gt := ((z.bind k P).room k (frameWidth k)).wide
  exact join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (join gt (.logical (.premise .zero))
      (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))))

def carriedHistory : z.conclusionAt k P.guarded (z.sourceRows k P.guarded) :=
  z.runFrame k P (z.carriedProof k P.guarded)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
