import TimeTravelZF.CertificateSessionMinimumSeedSelectionLaunch
import TimeTravelZF.CertificateSessionMinimumSeedFieldReduction
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineJoint
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
open Program PRLogic PRA Parameter
open Uniform.Fields Uniform.Fields.SeedScanner
open Slot.Launch (Symbols)
set_option maxHeartbeats 450000
set_option maxRecDepth 9000
set_option pp.maxSteps 140

variable (b : Setup) (seed : Term 2 → Term 2) (H V : OpenData 33) (L : Aux.Ctx)

def selectedAnswer : b.chosenAnswer b.fixedArgs b.rootSlots seed H V L :=
  b.ordinaryAnswer (b.entire H L V) (b.rootSymbols seed (b.entire H L V))

variable {extra : Nat} (room : routeSpace b.k ≤ b.reserve)
  (space : baseSpace b.k extra ≤ b.reserve) (cap : LaunchBase.rowsWidth b.k ≤ extra)

def entryOfScan (xs : Term 2) (T : Symbols) (scan : b.baseChecked xs T)
    (room : routeSpace b.k ≤ b.reserve) (space : baseSpace b.k extra ≤ b.reserve)
    (cap : LaunchBase.rowsWidth b.k ≤ extra) :
    b.z.seedEntry b.k (b.seedPorts xs) b.readerSend b.readerReply T b.fixedArgs b.rootSlots :=
  b.ordinaryEntry xs T (b.routeFits room)
    (b.launchOrdinary space xs T (b.rowsFor space cap xs T) scan)

def selectedScan :=
  let xs := b.entire H L V
  b.baseChecked xs (b.rootSymbols seed xs)

include room space cap in
def selectedEntry (scan : b.selectedScan seed H V L) :
    b.chosenEntry b.fixedArgs b.rootSlots seed H V L :=
  b.entryOfScan (b.entire H L V) (b.rootSymbols seed (b.entire H L V)) scan room space cap

include room space cap in
def selectedEngineEntry (E : Engines) (u : Term 2)
    (sym : b.scan = E.guardedScan b.k u)
    (back : b.passes (b.engineBack E u (b.entire H L V)))
    (front : b.passes (b.engineFront seed E u (b.entire H L V)))
    (h : let xs := b.entire H L V
         b.engineRead E u xs (b.rootSymbols seed xs)) :
    b.chosenEntry b.fixedArgs b.rootSlots seed H V L :=
  b.selectedEntry seed H V L room space cap
    (b.readEngine seed E u (b.entire H L V) space sym back front h)

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
