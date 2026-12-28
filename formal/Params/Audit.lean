import Params.Combined
import Params.Decisions
import Params.Cover

open Ruzsa.Params
#print axioms Ruzsa.Params.band_parameters
#print axioms Ruzsa.Params.gap_of_short_intervals
#print axioms Ruzsa.Params.gap_of_cubes
#print axioms Ruzsa.Params.prime_for_band
#print axioms Ruzsa.Params.scan_sound
#print axioms Ruzsa.Params.middle_sound
#print axioms Ruzsa.Params.prime_sound
#print axioms Ruzsa.Params.middle_check
#print axioms Ruzsa.Params.prime_check
#print axioms Ruzsa.Params.eligible_sound
#print axioms Ruzsa.Params.fitsZ_iff_scaled
#print axioms Ruzsa.Params.Geometry.coverLift
#print axioms Ruzsa.Params.Geometry.normalLift
#print axioms Ruzsa.Params.select_finite
#print axioms Ruzsa.Params.select_tail
#print axioms Ruzsa.Params.select_parameters
#print axioms Ruzsa.Params.select_geometry
#print axioms Ruzsa.Params.mem_pts
#print axioms Ruzsa.Params.pts_height
#print axioms Ruzsa.Params.coverage
#check Ruzsa.Params.coverage
#check Ruzsa.Params.select_parameters_of_cubes
#check Ruzsa.Params.select_parameters_of_short_intervals
#check Ruzsa.Params.finite_geometry
#check Ruzsa.Params.tail_geometry
#print Ruzsa.Params.HasGeometry
#print Ruzsa.Params.PrimeGap
#eval (middleCodes.length, scan middleInterval 100000000 middleCodes)
#eval (primeCodes.length, scan primeInterval 457429345 primeCodes)

