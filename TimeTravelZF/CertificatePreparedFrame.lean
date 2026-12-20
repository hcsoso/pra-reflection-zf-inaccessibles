import TimeTravelZF.CertificateInstallHeader

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 4000000

open FamilyCode renaming left → takeL, right → takeR

open Inaccessible.Induction.Transfer.Funded (Model)

def baseState := Full.decodeAll (Term.var (n := 29))
def headerOf (f : Program 1) :=
  History.header (Dynamic.startInput f k (.var (n := 29) 20))

def prepared (f : Program 1) := Restart.available k (headerOf k f) baseState.current (.var 17)

def sourceCargo (f : Program 1) (s : Program 3) :=
  Dynamic.cargoAt f s (.var 20) k (headerOf k f).budget (.var 27) (.var 0) (.var 1)
    (.var 17) (.var 18) (.var 10) (.var 19)

theorem subPrepared (f : Program 1) :
    (Formula.conj (ready k) (physical k)).subst (rehead k f) = prepared k f := by
  unfold ready physical FamilyCode.fixed Layout.scheme
  rw [Formula.subst,Dynamic.subL,Dynamic.subL,Dynamic.subL,Dynamic.subL,Dynamic.subR,Full.subScheme]
  simp only [Term.subst]
  unfold prepared headerOf
  rw [← contextRehead]
  rfl

theorem subCargo (f : Program 1) (s : Program 3) :
    (Formula.conj (Symbolic.saved k f s) (pages k)).subst (rehead k f) = sourceCargo k f s := by
  let a := Frozen.rowArgs (Term.var (n := 29) 21) (.var 0) (.var 1) (.var 20)
    (.var 27) (.var 17) (.var 18) (.var 10) (.var 19) .zero .zero .zero .zero
  change (takeL (Dynamic.rows f s k a)).subst (rehead k f) = _
  rw [Dynamic.subL,Dynamic.subRows]
  unfold sourceCargo headerOf
  rw [← contextRehead]
  rfl

def cost := (z.bind k P).priceChannel k (frameWidth k)
def scanAt := (z.bind k P).scanner k (frameWidth k)
def siteAtFrame := (z.bind k P).siteChannel k (frameWidth k)

def preparedAt : z.conclusionAt k P.guarded (prepared k (z.cost k P.guarded)) := by
  rw [← subPrepared]
  have gt := ((z.bind k P.guarded).room k (frameWidth k)).wide
  apply z.installHeader k P.guarded
  apply z.runFrame k P
  exact join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cargoHistory :
    z.conclusionAt k P.guarded (sourceCargo k (z.cost k P.guarded) (z.scanAt k P.guarded)) := by
  rw [← subCargo]
  exact z.installHeader k P.guarded (z.runFrame k P (z.carriedProof k P.guarded).conjRight)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
