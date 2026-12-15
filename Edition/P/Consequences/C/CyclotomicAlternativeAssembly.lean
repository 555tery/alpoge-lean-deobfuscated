/- Reading edition
Proves the cyclotomic alternative derived from theta data by feeding eleven previously
established component results into the corresponding assembly lemma.
-/

import P.Arithmetic.C.CyclotomicAlternativeAssembly
import P.Arithmetic.C.CartanJPoleAndHeightEstimates
import P.Arithmetic.C.CartanNormalizerSumGaloisDescent
import P.Arithmetic.N.NormalizerThetaLocalOrderBound
import P.Arithmetic.A.ArchimedeanModularValueBound
import P.Arithmetic.N.NormalizerThetaPowerModularity
import P.Arithmetic.F.FundamentalDomainEtaThetaBounds
import P.Arithmetic.D.DiscriminantOrE4LowerBound
import P.Arithmetic.W.WeilEntryConjugateBound
import P.Arithmetic.C.ComplexEmbeddingAutomorphism
import P.Arithmetic.T.ThetaEtaInitialCoefficientRecovery

namespace ArithmeticResults

open ArithmeticCore.ExtendedVars.RationalPlaces

theorem cyclotomic_alternative_of_theta_data_proof : CyclotomicAlternativeOfThetaData :=
  cyclotomic_alternative_assembly cartan_j_height_alternative normalizer_sum_galois_descent
      normalizer_order_bound_of_modular archimedean_bound_assembly normalizer_theta_power_modularity
    theta_eta_qexp_of_transformation embeddings_differ_by_automorphism weil_entries_conj_bounded
        fundamental_domain_eta_theta_bounds discriminant_or_E4_lower

end ArithmeticResults
