import SylvesterOrderBase
import SylvesterBatch12
namespace Sylvester
set_option maxRecDepth 12000
theorem order12 : certified 130456 131069 batch12 := by
  constructor <;> decide +kernel
theorem len12 : batch12.length = 113 := by decide +kernel
end Sylvester
